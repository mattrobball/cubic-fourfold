module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.Category.TopPair
public import TauCeti.Topology.Category.TopPair.Quotient
import Mathlib.Topology.Compactification.OnePoint.Basic

public section

open CategoryTheory

namespace HodgeAtoms

/-- A complement homeomorphism, together with surjectivity on the collapsed subspace,
identifies the pointed quotients of the two pairs. -/
@[blueprint "complement_transfer_quotient_homeomorphism"]
theorem relative_pair_cohomology_complement_transfer_quotient_homeomorphism
    {X Y : TopCat} {A : Set X} {B : Set Y}
    (F : TopPair.ofSubset A ⟶ TopPair.ofSubset B)
    (hAB : ∀ x ∈ A, (TopPair.Hom.fst F) x ∈ B)
    (hBA : ∀ y ∈ B, ∃ x ∈ A, (TopPair.Hom.fst F) x = y)
    (hcompl : ∃ e : ↥Aᶜ ≃ₜ ↥Bᶜ,
      ∀ x : ↥Aᶜ, ((e x : Y) = (TopPair.Hom.fst F) (x : X)))
    (hAclosed : IsClosed A) (hBclosed : IsClosed B)
    (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hcompX : CompactSpace X) (hcompY : CompactSpace Y)
    (ht2X : T2Space X) (ht2Y : T2Space Y) :
    IsIso (TopPair.ordinaryPairQuotientMap F) := by
  classical
  rcases hcompl with ⟨e, he⟩
  let P := TopPair.ofSubset A
  let Q := TopPair.ofSubset B
  let y := Q.ordinaryPairQuotientBasepoint
  let f : X ⟶ Q.ordinaryPairQuotient := TopPair.Hom.fst F ≫ Q.ordinaryPairQuotientπ
  have hT2 : T2Space Q.ordinaryPairQuotient := by
    let C := ↥Bᶜ
    letI : CompactSpace Y := hcompY
    letI : T2Space Y := ht2Y
    have hBopen : IsOpen Bᶜ := hBclosed.isOpen_compl
    letI : LocallyCompactSpace C := hBopen.locallyCompactSpace
    letI : T2Space C := inferInstance
    letI : T2Space (OnePoint C) := by infer_instance
    let g : Y → OnePoint C := fun z => if hz : z ∈ B then OnePoint.infty else (⟨z, hz⟩ : C)
    have hg : Continuous g := by
      refine continuous_def.2 fun U hU => ?_
      have hU := OnePoint.isOpen_def.mp hU
      by_cases hInfty : (OnePoint.infty : OnePoint C) ∈ U
      · let V : Set C := ((↑) : C → OnePoint C) ⁻¹' U
        let K : Set C := Vᶜ
        have hK : IsCompact K := hU.1 hInfty
        have hclosed : IsClosed (Subtype.val '' K : Set Y) :=
          (hK.image continuous_subtype_val).isClosed
        have hpre : g ⁻¹' U = (Subtype.val '' K)ᶜ := by
          ext z
          by_cases hz : z ∈ B
          · simp [g, hz, V, K, hInfty]
          · let zC : C := ⟨z, hz⟩
            simp [g, hz, V, K, zC, hInfty]
        rw [hpre]
        exact hclosed.isOpen_compl
      · let V : Set C := ((↑) : C → OnePoint C) ⁻¹' U
        obtain ⟨W, hW, hV⟩ := isOpen_induced_iff.mp hU.2
        have himage : IsOpen (Subtype.val '' V : Set Y) := by
          have hEq : Subtype.val '' V = Bᶜ ∩ W := by
            dsimp [V]
            rw [← hV]
            ext z
            simp [and_comm]
          rw [hEq]
          exact hBopen.inter hW
        have hpre : g ⁻¹' U = Subtype.val '' V := by
          ext z
          by_cases hz : z ∈ B
          · simp [g, hz, V, hInfty]
          · let zC : C := ⟨z, hz⟩
            simp [g, hz, V, zC, hInfty]
        rw [hpre]
        exact himage
    let g' : Q.fst → OnePoint C := fun z => g (by change Y; exact z)
    have hg' : Continuous g' := by
      change Continuous g
      exact hg
    letI : CompactSpace Q.fst := by
      change CompactSpace Y
      exact hcompY
    haveI : T2Space (OnePoint C) := inferInstance
    let f' : Q.fst ⟶ TopCat.of (OnePoint C) := TopCat.ofHom ⟨g', hg'⟩
    have hrange (z : Q.fst) : z ∈ Set.range Q.map ↔ (z : Y) ∈ B := by
      let zY : Y := by
        change Y
        exact z
      change (∃ b : ↥B, (b : Y) = zY) ↔ zY ∈ B
      simp
    have hbase : ∀ z, f' z = OnePoint.infty ↔ z ∈ Set.range Q.map := by
      intro z
      let zY : Y := by
        change Y
        exact z
      have hginfty : f' z = (OnePoint.infty : OnePoint C) ↔ zY ∈ B := by
        change g zY = OnePoint.infty ↔ zY ∈ B
        by_cases hz : zY ∈ B <;> simp [g, hz]
      exact hginfty.trans (hrange z).symm
    have hinj' : ∀ z z', z ∉ Set.range Q.map → f' z = f' z' → z = z' := by
      intro z z' hz h
      let zY : Y := by
        change Y
        exact z
      let z'Y : Y := by
        change Y
        exact z'
      have hzB : zY ∉ B := by
        intro hzB
        exact hz ((hrange z).2 hzB)
      have hz'B : z'Y ∉ B := by
        intro hz'B
        have hzprimeInfty : f' z' = OnePoint.infty := (hbase z').2 ((hrange z').2 hz'B)
        have hzNotInfty : f' z ≠ OnePoint.infty := fun hzInfty => hz ((hbase z).mp hzInfty)
        exact hzNotInfty (h ▸ hzprimeInfty)
      have hval : (⟨zY, hzB⟩ : C) = ⟨z'Y, hz'B⟩ := by
        have hsome : ((⟨zY, hzB⟩ : C) : OnePoint C) =
            ((⟨z'Y, hz'B⟩ : C) : OnePoint C) := by
          change g' z = g' z' at h
          change g zY = g z'Y at h
          simpa [g, hzB, hz'B] using h
        exact OnePoint.coe_eq_coe.mp hsome
      change zY = z'Y
      exact congrArg Subtype.val hval
    have hsurj' : ∀ z, z ≠ (OnePoint.infty : OnePoint C) → ∃ x, f' x = z := by
      intro z hz
      cases z with
      | infty => exact (hz rfl).elim
      | coe c =>
        let cY : Q.fst := by
          change Y
          exact (c : Y)
        refine ⟨cY, ?_⟩
        change g' cY = (c : OnePoint C)
        have hcY : (cY : Y) = (c : Y) := rfl
        dsimp [g']
        rw [hcY]
        dsimp [g]
        split_ifs with hB
        · exact (c.property hB).elim
        · congr 1
    let hq := Q.ordinaryPairQuotientHomeomorph f' (OnePoint.infty : OnePoint C) hbase hinj' hsurj'
    exact hq.symm.t2Space
  letI : CompactSpace P.fst := by
    change CompactSpace X
    exact hcompX
  letI : T2Space Q.ordinaryPairQuotient := hT2
  have hy : ∀ x, f x = y ↔ x ∈ Set.range P.map := by
    intro x
    let xP : P.fst := by
      change X
      exact x
    let fxQ : Q.fst := (TopPair.Hom.fst F) xP
    let fxY : Y := by
      change Y
      exact fxQ
    change Q.ordinaryPairQuotientπ fxQ = y ↔ x ∈ Set.range P.map
    rw [Q.ordinaryPairQuotientπ_eq_basepoint_iff fxQ]
    have hmemP : x ∈ Set.range P.map ↔ (x : X) ∈ A := by
      change (∃ a : ↥A, (a : X) = x) ↔ x ∈ A
      simp
    have hmemQ : fxQ ∈ Set.range Q.map ↔ fxY ∈ B := by
      change (∃ b : ↥B, (b : Y) = fxY) ↔ fxY ∈ B
      simp
    rw [hmemQ, hmemP]
    constructor
    · intro hx
      by_contra hxA
      have hxB : (e ⟨(x : X), hxA⟩ : Y) ∉ B := (e ⟨(x : X), hxA⟩).property
      have heq : (e ⟨(x : X), hxA⟩ : Y) = fxY := by
        change (e ⟨(x : X), hxA⟩ : Y) = (TopPair.Hom.fst F) xP
        exact he ⟨(x : X), hxA⟩
      exact hxB (heq ▸ hx)
    · intro hxA
      change (TopPair.Hom.fst F) x ∈ B
      exact hAB (x : X) hxA
  have hinj : ∀ (x x' : X), x ∉ Set.range P.map → f x = f x' → x = x' := by
    intro x x' hx hquot
    let xP : P.fst := by
      change X
      exact x
    let x'P : P.fst := by
      change X
      exact x'
    let fxQ : Q.fst := (TopPair.Hom.fst F) xP
    let fx'Q : Q.fst := (TopPair.Hom.fst F) x'P
    have hmemP : x ∈ Set.range P.map ↔ x ∈ A := by
      change (∃ a : ↥A, (a : X) = x) ↔ x ∈ A
      simp
    have hmemQ (z : Q.fst) : z ∈ Set.range Q.map ↔ (z : Y) ∈ B := by
      let zY : Y := by
        change Y
        exact z
      change (∃ b : ↥B, (b : Y) = zY) ↔ zY ∈ B
      simp
    have hxA : x ∉ A := fun h ↦ hx (hmemP.mpr h)
    have hxB : (fxQ : Y) ∉ B := by
      intro h
      have hnot : (e ⟨x, hxA⟩ : Y) ∉ B := (e ⟨x, hxA⟩).property
      have heq : (e ⟨x, hxA⟩ : Y) = (fxQ : Y) := by
        change (e ⟨x, hxA⟩ : Y) = (TopPair.Hom.fst F) xP
        exact he ⟨x, hxA⟩
      exact hnot (heq ▸ h)
    have hquot' : Q.ordinaryPairQuotientπ fxQ = Q.ordinaryPairQuotientπ fx'Q := by
      change Q.ordinaryPairQuotientπ ((TopPair.Hom.fst F) xP) =
        Q.ordinaryPairQuotientπ ((TopPair.Hom.fst F) x'P)
      exact hquot
    rcases (Q.ordinaryPairQuotientπ_eq_iff fxQ fx'Q).1 hquot' with heq | ⟨hB, _⟩
    · have hF : (TopPair.Hom.fst F) xP = (TopPair.Hom.fst F) x'P :=
        congrArg (fun z : Q.fst => (z : Y)) heq
      have hx'A : x' ∉ A := by
        intro hx'A
        have hx'B : (fx'Q : Y) ∈ B := by
          change (TopPair.Hom.fst F) x'P ∈ B
          exact hAB x' hx'A
        have heq : (fxQ : Y) = (fx'Q : Y) := by
          change (TopPair.Hom.fst F) xP = (TopPair.Hom.fst F) x'P
          exact hF
        exact hxB (heq ▸ hx'B)
      have hsub : (⟨x, hxA⟩ : ↥Aᶜ) = ⟨x', hx'A⟩ := e.injective (by
        apply Subtype.ext
        change (e ⟨x, hxA⟩ : Y) = (e ⟨x', hx'A⟩ : Y)
        rw [he ⟨x, hxA⟩, he ⟨x', hx'A⟩]
        exact hF)
      exact congrArg Subtype.val hsub
    · exact (hxB ((hmemQ fxQ).mp hB)).elim
  have hsurj : ∀ z, z ≠ y → ∃ x, f x = z := by
    intro z hz
    rcases Q.exists_ordinaryPairQuotientπ_or_eq_basepoint z with ⟨y', rfl⟩ | hybase
    · have hyB : y' ∉ B := by
        intro hyB
        apply hz
        exact (Q.ordinaryPairQuotientπ_eq_basepoint_iff y').2 ⟨⟨y', hyB⟩, rfl⟩
      obtain ⟨x, hx⟩ := e.surjective ⟨y', hyB⟩
      refine ⟨(x : X), ?_⟩
      change Q.ordinaryPairQuotientπ ((TopPair.Hom.fst F) (x : X)) =
        Q.ordinaryPairQuotientπ y'
      rw [← he x]
      exact congrArg Q.ordinaryPairQuotientπ (congrArg Subtype.val hx)
    · exact (hz hybase).elim
  let eQ := P.ordinaryPairQuotientHomeomorph f y hy hinj hsurj
  have hmap : TopPair.ordinaryPairQuotientMap F = (TopCat.isoOfHomeo eQ).hom := by
    apply TopPair.ordinaryPairQuotient_hom_ext
    · rw [TopPair.ordinaryPairQuotientπ_naturality]
      ext x
      change f x =
        (P.ordinaryPairQuotientHomeomorph f y hy hinj hsurj) (P.ordinaryPairQuotientπ x)
      exact (TopPair.ordinaryPairQuotientHomeomorph_π (P := P) (f := f) (y := y)
        hy hinj hsurj x).symm
    · rw [TopPair.ordinaryPairQuotientMap_basepoint]
      change Q.ordinaryPairQuotientBasepoint =
        (P.ordinaryPairQuotientHomeomorph f y hy hinj hsurj) P.ordinaryPairQuotientBasepoint
      simpa [eQ, y] using
        (TopPair.ordinaryPairQuotientHomeomorph_basepoint (P := P) (f := f) (y := y)
          hy hinj hsurj).symm
  rw [hmap]
  infer_instance

end HodgeAtoms
