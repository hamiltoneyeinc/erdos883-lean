module

public import Erdos883.OrderedHall

public section

/-! Finite exact-rank certificates for the odd cycles up to 255. -/

namespace Erdos883
namespace SmallRange
open Finset

private def every (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | i + 1 => p i && every p i

private theorem every_spec {p : ℕ → Bool} {n : ℕ} (h : every p n = true) :
    ∀ i < n, p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact ih hr i hi
    · exact hl

private def count (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | q + 1 => count p q + (p (q+1)).toNat

private theorem count_eq (p : ℕ → Bool) (q : ℕ) :
    count p q = ((Icc 1 q).filter fun z => p z).card := by
  induction q with
  | zero => simp [count]
  | succ q ih =>
    rw [count, ih, ← insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ q+1), filter_insert]
    have hn : q+1 ∉ ((Icc 1 q).filter fun z => p z) := by simp
    cases p (q+1) <;> simp [hn]

/-- Each base-256 digit is one coprimality test. Intersection is bitwise AND,
and reduction modulo 255 sums the digits of the intersection. -/
private def mask (v : ℕ) : ℕ → ℕ
  | 0 => 0
  | q + 1 => 256 * mask v q + (decide (Nat.Coprime (q+1) v)).toNat

private theorem and_byte (a b : ℕ) (s t : Bool) :
    (256*a + s.toNat) &&& (256*b + t.toNat) = 256*(a &&& b) + (s && t).toNat := by
  let u := (256*a + s.toNat) &&& (256*b + t.toNat)
  have hd : u / 256 = a &&& b := by
    change _ / 2^8 = _
    rw [Nat.and_div_two_pow]
    congr 1 <;> cases s <;> cases t <;> simp <;> omega
  have hm : u % 256 = (s && t).toNat := by
    change _ % 2^8 = _
    rw [Nat.and_mod_two_pow]
    cases s <;> cases t <;> simp
  have := Nat.mod_add_div u 256
  change u = _
  omega

private theorem mask_pool (x y q : ℕ) :
    ((mask x q &&& mask y q) % 255) ≤ (pairPool q x y).card := by
  let p (z : ℕ) := decide (Nat.Coprime z x) && decide (Nat.Coprime z y)
  have he : (mask x q &&& mask y q) % 255 = count p q % 255 := by
    induction q with
    | zero => simp [mask, count]
    | succ q ih =>
      simp only [mask, and_byte, count]
      change (256 * (mask x q &&& mask y q) + (p (q+1)).toNat) % 255 = _
      omega
  rw [he]
  apply (Nat.mod_le ..).trans
  rw [count_eq]
  exact card_le_card fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,
    Nat.coprime_mul_iff_right.mpr (by simpa [p] using (mem_filter.mp hz).2)⟩

/-- Tables have one unsigned byte per index, least significant byte first. -/
private def byte (table i : ℕ) := table / 256^i % 256

private structure Ranking where
  size : ℕ
  ranks : ℕ

private def Ranking.rank (s : Ranking) (x : ℕ) :=
  if x % 2 = 1 ∧ x/2 < s.size then byte s.ranks (x/2) else s.size

private def degree (s : Ranking) (table r : ℕ) :=
  if r < s.size then if r = 0 then 10000 else byte table r else 0

private def pairCheck (s : Ranking) (hi q table : ℕ) : Bool :=
  every (fun r => decide (degree s table (r+1) ≤ degree s table r)) s.size &&
  every (fun i => every (fun j =>
    let x := 2*i+1
    let y := 2*j+1
    decide (degree s table (max (s.rank x) (s.rank y)) ≤
      (mask x q &&& mask y q) % 255)) i) ((hi+1)/2)

private theorem pair_sound {s : Ranking} {hi q table n q' : ℕ}
    (h : pairCheck s hi q table = true) (hn : n ≤ hi) (hq : q ≤ q') :
    rankPairBound n q' s.rank (degree s table) := by
  obtain ⟨hm, hp⟩ := Bool.and_eq_true_iff.mp h
  have anti : Antitone (degree s table) := by
    apply antitone_nat_of_succ_le
    intro r
    by_cases hr : r < s.size
    · exact of_decide_eq_true (every_spec hm r hr)
    · simp [degree, hr, show ¬ r+1 < s.size by omega]
  have lower {i j : ℕ} (hi' : i < (hi+1)/2) (hj : j < i) :
      degree s table (max (s.rank (2*i+1)) (s.rank (2*j+1))) ≤
        (pairPool q (2*i+1) (2*j+1)).card :=
    (of_decide_eq_true (every_spec (every_spec hp i hi') j hj)).trans (mask_pool ..)
  intro x hx y hy hne r hxr hyr
  apply (anti (max_le hxr hyr)).trans
  apply le_trans _ (card_le_card (show pairPool q x y ⊆ pairPool q' x y from
    filter_subset_filter _ (Icc_subset_Icc_right hq)))
  obtain ⟨hx, i, rfl⟩ := mem_filter.mp hx
  obtain ⟨hy, j, rfl⟩ := mem_filter.mp hy
  have := (mem_Icc.mp hx).2
  have := (mem_Icc.mp hy).2
  rcases lt_or_gt_of_ne (show i ≠ j by rintro rfl; exact hne rfl) with hij | hij
  · simpa only [max_comm (s.rank (2*j+1)), pairPool, mul_comm (2*j+1) (2*i+1)] using
      lower (by omega : j < (hi+1)/2) hij
  · exact lower (by omega) hij

/-- When at most `d` vertices may be discarded, `cuts[d]` is the last
retained rank. Two endpoint estimates can use the same ambient ranking. -/
private structure Span where
  lo : ℕ
  hi : ℕ
  switch : ℕ
  budget : ℕ
  cuts : ℕ
  evenDegrees : ℕ
  allDegrees : ℕ

private def Span.cut (c : Span) (d : ℕ) :=
  let last := (c.hi+1)/2-1
  if c.cuts = 0 then last - min d last else byte c.cuts (min d last)

private def tailPred (s : Ranking) (r x : ℕ) : Bool :=
  x % 2 == 1 && decide (r < s.rank x)

private def hallCheck (s : Ranking) (c : Span) : Bool :=
  every (fun d => decide (count (tailPred s (c.cut d)) c.hi ≤ d)) ((c.hi+1)/2) &&
  (every (fun b => every (fun j => decide
    (b+j < degree s c.evenDegrees (c.cut (b+(j-1))))) (c.hi/6)) c.switch &&
   every (fun j => decide
    (c.budget+j < degree s c.allDegrees (c.cut (c.switch+(j-1))))) (c.hi/6))

private structure Checked (s : Ranking) (c : Span) : Prop where
  even : pairCheck s c.hi (c.lo/2) c.evenDegrees = true
  all : pairCheck s c.hi c.lo c.allDegrees = true
  hall : hallCheck s c = true
  cost : every (fun n => decide (n-threshold n+n/6 ≤ c.budget)) (c.hi+1) = true

private theorem of_span {s : Ranking} {c : Span} (cert : Checked s c)
    {n l : ℕ} (hn : 6 ≤ n) (hlo : c.lo ≤ n) (hhi : n ≤ c.hi)
    (hl : 1 ≤ l) (hlm : l ≤ n/6)
    {A : Finset ℕ} (hA : A ⊆ Icc 1 n) (hc : threshold n < A.card) :
    2*l+1 ∈ (coprimeGraph.induce (A : Set ℕ)).oddCycleLengths := by
  apply odd_cycle_of_exact_rank hn hl hlm s.rank (degree s c.evenDegrees)
    (degree s c.allDegrees) (pair_sound cert.even hhi (by omega))
    (pair_sound cert.all hhi hlo) _ hA hc
  have hbudget := of_decide_eq_true (every_spec cert.cost n (by omega))
  obtain ⟨ht, hh⟩ := Bool.and_eq_true_iff.mp cert.hall
  obtain ⟨hev, hal⟩ := Bool.and_eq_true_iff.mp hh
  have tail (d : ℕ) : ((odds n).filter (fun x => c.cut d < s.rank x)).card ≤ d := by
    let e := min d ((c.hi+1)/2-1)
    have ee : c.cut e = c.cut d := by simp [Span.cut, e]
    have h := of_decide_eq_true (every_spec ht e (by dsimp [e]; omega))
    change count (tailPred s (c.cut e)) c.hi ≤ e at h
    rw [ee, count_eq] at h
    apply (card_le_card ?_).trans (h.trans (min_le_left ..))
    intro x hx
    obtain ⟨ho, hr⟩ := mem_filter.mp hx
    obtain ⟨hx, k, hk⟩ := mem_filter.mp ho
    have hodd : x % 2 = 1 := by omega
    exact mem_filter.mpr ⟨Icc_subset_Icc_right hhi hx, by simp [tailPred, hr, hodd]⟩
  intro b _
  have gaps {v : ℕ} (hv : v ≤ b) (j : Fin l) :
      H (((odds n).filter (fun x => c.cut (v+(j.val-1)) < s.rank x)).card-b) ≤ j.val := by
    have := tail (v+(j.val-1))
    unfold H
    split_ifs <;> omega
  by_cases hb : b < c.switch
  · left
    intro j
    exact ⟨_, gaps (le_refl b) j, of_decide_eq_true
      (every_spec (every_spec hev b hb) j.val (by have := j.isLt; omega))⟩
  · right
    intro j
    have h := of_decide_eq_true (every_spec hal j.val (by have := j.isLt; omega))
    exact ⟨_, gaps (by omega : c.switch ≤ b) j, lt_of_le_of_lt (by omega) h⟩


private def rank11 : Ranking := ⟨6,
  0x20501030400⟩

private theorem span11 : Checked rank11
    ⟨6, 11, 3, 5, 0,
     0x202030303ff,
     0x303050606ff⟩ := by constructor <;> decide +kernel

private def rank18 : Ranking := ⟨9,
  0x20801040703050600⟩

private theorem span14 : Checked rank18
    ⟨12, 14, 2, 7, 0x10304050607,
     0x303030506060606ff,
     0x60606090a0b0c0cff⟩ := by constructor <;> decide +kernel

private theorem span18 : Checked rank18
    ⟨15, 18, 4, 9, 0,
     0x304040506060707ff,
     0x608080a0c0c0e0eff⟩ := by constructor <;> decide +kernel

private def rank28 : Ranking := ⟨14,
  0xb08010d05040c03020a06070900⟩

private theorem span26 : Checked rank28
    ⟨19, 26, 6, 13, 0x102030405060708090a0c0d,
     0x4040505050707080909090909ff,
     0x9090b0b0b0e0e101111111213ff⟩ := by constructor <;> decide +kernel

private theorem span28 : Checked rank28
    ⟨27, 28, 5, 13, 0,
     0x6060707070a0a0b0b0b0b0c0dff,
     0xc0c0e0e0e131316171717181aff⟩ := by constructor <;> decide +kernel

private def rank41 : Ranking := ⟨21,
  0x31202101101070f0c061305041409080e0a0b0d00⟩

private theorem span38 : Checked rank41
    ⟨29, 38, 9, 19, 0x1020405060708090a0b0c0d0e0f10111314,
     0x5050505060808080a0a0b0c0d0e0e0e0e0e0e0eff,
     0xb0b0b0b0d101010141417191a1b1b1b1c1d1d1dff⟩ := by constructor <;> decide +kernel

private theorem span41 : Checked rank41
    ⟨39, 41, 8, 20, 0,
     0x8080808090b0b0b0e0e10111111111112131313ff,
     0x10101010121515151c1c1f212223232324252526ff⟩ := by constructor <;> decide +kernel

private def rank59 : Ranking := ⟨30,
  0x41a1203190f021d01091808131707061611051b0b0a1c0d0c150e101400⟩

private theorem span50 : Checked rank59
    ⟨42, 50, 9, 25, 0x10205060708090a0b0c0d0e0f10111314151617181b1c1d,
     0x80808080808080909090d0e0e0e111113131314151515151515151515ff,
     0x111111111111111313131a1d1d1d21212425262728282828292a2a2a2aff⟩ := by constructor <;> decide +kernel

private theorem span59 : Checked rank59
    ⟨51, 59, 11, 29, 0,
     0x90909090909090b0b0b0f0f1111141416161717181818181819191919ff,
     0x141414141414141717171f1f232328282c2c2e2e303030303031313132ff⟩ := by constructor <;> decide +kernel

private def rank82 : Ranking := ⟨41,
  0x1e051728040321021925010c20180b1f140a27090822071a23060e1d160d24100f2611121c13151b00⟩

private theorem span74 : Checked rank82
    ⟨60, 74, 15, 37, 0x1020304060708090a0b0c0d0e0f1011121314151618191a1b1c1d1f2021222324252627,
     0xb0b0b0b0b0b0b0c0c0c0d0d0d0d12121214141418181a1b1c1c1c1d1e1e1e1e1e1e1e1e1e1e1e1eff,
     0x181818181818181919191b1b1b1b2525252929292f2f3335363738393a3a3a3a3a3a3b3c3c3c3c3cff⟩ := by constructor <;> decide +kernel

private theorem span82 : Checked rank82
    ⟨75, 82, 14, 40, 0,
     0xf0f0f0f0f0f0f0f0f0f11111111151517171a1a1d1d202122222323232323232323242525252525ff,
     0x20202020202020202020232323232b2b2f2f34343b3b40424444464647474747474748494949494aff⟩ := by constructor <;> decide +kernel

private def rank110 : Ranking := ⟨55,
  0x6053604033002212b1f012a2010280f1e350e0d290c22320b0a2d23092c1b083407142e13242f1211271d15311716331819261a1c2500⟩

private theorem span107 : Checked rank110
    ⟨83, 107, 25, 53, 0x1020304050708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f30313233343536,
     0x11111111111111111111111212121313131317171718181a1a1d1d212123242526272727272829292929292929292929292929292929ff,
     0x242424242424242424242425252527272727303030313135353a3a424246494b4c4e4f4f4f5051515151515151515152535353535353ff⟩ := by constructor <;> decide +kernel

private theorem span110 : Checked rank110
    ⟨108, 110, 18, 55, 0,
     0x1616161616161616161717171717191919191e1e1e1f1f222226262b2b2e2f3131333434343434343434343434343435363636363636ff,
     0x2e2e2e2e2e2e2e2e2e2f2f2f2f2f323232323e3e3e3f3f44444b4b55555b5e61626566666667686868686868686868696a6a6a6a6a6bff⟩ := by constructor <;> decide +kernel

private def rank140 : Ranking := ⟨70,
  0x504442203370227361f233c2a0135121145100f3e0e2934260d332b0c320b28430a0938082c4007063a2d163921154214133b192e3d181731251a3f1b1c411d1e3020242f00⟩

private theorem span140 : Checked rank140
    ⟨111, 140, 33, 70, 0,
     0x16161616161616161616161717171818181818191919191e1e1e1f2020222222232328292b2b2e2e3032333435353535353536373737373737373737373737373737373737ff,
     0x2f2f2f2f2f2f2f2f2f2f2f3030303131313131333333334040404142424647474848515257575d5d6164666869696a6b6b6b6c6d6d6d6d6d6d6d6d6d6d6d6d6e6f6f6f6f6fff⟩ := by constructor <;> decide +kernel

private def rank170 : Ranking := ⟨85,
  0x230553042a4103324702014e31284014135229123f112e3e252b4933103d0f0e540d0c4b0b34432f0a4235093c08305107064418364d171645371546271c501b1a4819384a1e1d3b2d1f4c20214f22243a262c3900⟩

private theorem span170 : Checked rank170
    ⟨141, 170, 36, 85, 0,
     0x1a1a1d1d1d1d1d1d1d1d1d1d1d1d1d1e1e1e1e1f1f1f1f1f2020202027272727282829292b2c2c2c2c2d2e2e3136363b3b3d3d3f4041424344444444444444454646464646464646464646464646464646464646ff,
     0x37373b3b3b3b3b3b3b3b3b3c3c3c3c3d3d3d3d3e3e3e3e3e404040405151515253535454585a5b5b5b5e5f5f656e6e77777b7b7e80838586878787888989898a8b8b8b8b8b8b8b8b8b8b8b8b8b8b8c8d8d8d8d8dff⟩ := by constructor <;> decide +kernel

private def rank200 : Ranking := ⟨100,
  0x7066105045c2f3b4b03024a4201522a1762163149153a5414135b3930481211603210470f364d2c33563c0e4c0d0c630b0a58093e4f37084e3d1e461d385f1c1b501a3f5a1918514021532e205e1f235522415725244535265927285d292b442d344300⟩

private theorem span200 : Checked rank200
    ⟨171, 200, 41, 100, 0,
     0x21212124242424242424242424242424242424252525252526262626262727272730303030313132333333353536363638393a3d3e434348484a4a4c4e5051515152535353535353535353545555555555555555555555555555555555555555555555ff,
     0x4343434848484848484848484848484a4a4a4a4b4b4b4b4b4c4c4c4c4c4e4e4e4e626262626464666767676b6b6e6e6e7273757b7d868690909494989b9fa1a2a3a4a5a5a6a7a7a7a7a7a7a8a9a9a9a9a9a9a9a9a9a9a9a9a9a9a9aaabababababababff⟩ := by constructor <;> decide +kernel

private def rank230 : Ranking := ⟨115,
  0x4036f02315638435501355e42375419187017166a3441531514524c13602e12711139511045620f0e694436590d0c6e3a0b580a3e57303b6446095c0807720605661f475b3f1e5a481d501c406d1b1a5d23496822215f4a206133266c252463274b6529284f3d2a672b2c6b2d2f4e323c4d00⟩

private theorem span230 : Checked rank230
    ⟨201, 230, 45, 115, 0,
     0x26262629292929292929292929292a2a2a2a2a2a2a2a2b2b2b2b2b2b2c2c2c2c2c2c2d2d2d2d383838383939393a3a3b3b3b3d3f40404043434445454849494b4b4f545458585a5b5d5e5f606060616262626262626262626364646464646464646464646464646464646464646464646464ff,
     0x4f4f4f545454545454545454545456565757585858585959595959595a5a5a5a5a5a5c5c5c5c7474747476767778787979797d8082828288888a8b8b91949496969fa9a9afafb4b7bbbdbec0c1c1c2c3c3c3c4c5c5c5c5c5c6c7c7c7c7c7c7c7c7c7c7c7c7c7c7c7c7c7c7c7c7c8c9c9c9c9ff⟩ := by constructor <;> decide +kernel

private def rank255 : Ranking := ⟨128,
  0x7c37046036545903025f48017b18177a16355e3e475d153869463d5c14137d1211753b4a5b100f5a530e6b320d7e0c3f620b4c6d0a09744b3c6108077940066505446434416f4d2163201f7f1e1d711c4e67451b664f1a5819497826256824507323226a51286c3a27772a296e2b52702d2c57432e722f307631335639425500⟩

private theorem span255 : Checked rank255
    ⟨231, 255, 44, 127, 0,
     0x2c2c2c2c2c3030303030303030303030303031313131313132323232323232333333333333333434343434424242424243434445454546474747494a4a4a4d4d4e50505354545455565b5b6161656567686b6d6d6e6f6f6f707171717171717171717171717172737373737373737373737373737373737373737373737373ff,
     0x5959595959606060606060606060606061616363646465656666666666666667676767676767696969696985858585858788898b8b8b8c8e8e8e929494949c9c9da0a0a6a9aaaaacadb7b7c2c2cacaced1d6d9dadcdddedfe0e1e1e1e1e2e3e3e3e3e3e3e3e3e4e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e6e7e7e7e7ff⟩ := by constructor <;> decide +kernel

end SmallRange

open SmallRange in
theorem erdos_883_part_i_le_255 {n : ℕ} (hn : n ≤ 255)
    {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 n) (hc : threshold n < A.card)
    {k : ℕ} (hk_odd : Odd k) (hk3 : 3 ≤ k) (hkn : k ≤ n / 3 + 1) :
    k ∈ (coprimeGraph.induce (A : Set ℕ)).oddCycleLengths := by
  obtain ⟨l, rfl⟩ := hk_odd
  have hn6 : 6 ≤ n := by omega
  have hl : 1 ≤ l := by omega
  have hlm : l ≤ n/6 := by omega
  by_cases h : n ≤ 11
  · exact of_span span11 hn6 (show 6 ≤ n by omega) h hl hlm hA hc
  by_cases h : n ≤ 14
  · exact of_span span14 hn6 (show 12 ≤ n by omega) h hl hlm hA hc
  by_cases h : n ≤ 18
  · exact of_span span18 hn6 (show 15 ≤ n by omega) h hl hlm hA hc
  by_cases h : n ≤ 26
  · exact of_span span26 hn6 (show 19 ≤ n by omega) h hl hlm hA hc
  by_cases h : n ≤ 28
  · exact of_span span28 hn6 (show 27 ≤ n by omega) h hl hlm hA hc
  by_cases h : n ≤ 38
  · exact of_span span38 hn6 (show 29 ≤ n by omega) h hl hlm hA hc
  by_cases h : n ≤ 41
  · exact of_span span41 hn6 (show 39 ≤ n by omega) h hl hlm hA hc
  by_cases h : n ≤ 50
  · exact of_span span50 hn6 (show 42 ≤ n by omega) h hl hlm hA hc
  by_cases h : n ≤ 59
  · exact of_span span59 hn6 (show 51 ≤ n by omega) h hl hlm hA hc
  by_cases h : n ≤ 74
  · exact of_span span74 hn6 (show 60 ≤ n by omega) h hl hlm hA hc
  by_cases h : n ≤ 82
  · exact of_span span82 hn6 (show 75 ≤ n by omega) h hl hlm hA hc
  by_cases h : n ≤ 107
  · exact of_span span107 hn6 (show 83 ≤ n by omega) h hl hlm hA hc
  by_cases h : n ≤ 110
  · exact of_span span110 hn6 (show 108 ≤ n by omega) h hl hlm hA hc
  by_cases h : n ≤ 140
  · exact of_span span140 hn6 (show 111 ≤ n by omega) h hl hlm hA hc
  by_cases h : n ≤ 170
  · exact of_span span170 hn6 (show 141 ≤ n by omega) h hl hlm hA hc
  by_cases h : n ≤ 200
  · exact of_span span200 hn6 (show 171 ≤ n by omega) h hl hlm hA hc
  by_cases h : n ≤ 230
  · exact of_span span230 hn6 (show 201 ≤ n by omega) h hl hlm hA hc
  exact of_span span255 hn6 (show 231 ≤ n by omega) hn hl hlm hA hc

end Erdos883
