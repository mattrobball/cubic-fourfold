module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.FiberBundle.IsHomeomorphicTrivialBundle
public import Mathlib.Topology.FiberBundle.Trivialization
public section

open CategoryTheory Bundle

namespace HodgeAtoms

/-- A product chart over an open set determines a bundle trivialization of the map over that set,
provided the total space and the product are nonempty together. -/
@[blueprint "local_trivialization_power_basis_surjective_local_chart"]
theorem local_trivialization_power_basis_surjective_local_chart
    {TZ TD : TopCat.{0}} (πTop : TD ⟶ TZ) (F : TopCat.{0}) (U : Set TZ)
    (hOpen : IsOpen U)
    (hTrivial : IsHomeomorphicTrivialFiberBundle F
      (Set.MapsTo.restrict πTop.hom (πTop.hom ⁻¹' U) U (Set.mapsTo_preimage πTop.hom U)))
    (hNonempty : Nonempty TD ↔ Nonempty (TZ × F)) :
    ∃ t : Bundle.Trivialization F πTop.hom, t.baseSet = U := by
  obtain ⟨e, he⟩ := hTrivial
  have heVal : ∀ x : πTop.hom ⁻¹' U, ((e x).1 : TZ) = πTop.hom x.val :=
    fun x => congrArg Subtype.val (he x)
  classical
  set Fto : TD → TZ × F := fun x =>
    if h : πTop.hom x ∈ U then (((e ⟨x, h⟩).1 : TZ), (e ⟨x, h⟩).2)
    else Classical.choice (hNonempty.mp ⟨x⟩) with hFto
  set Finv : TZ × F → TD := fun y =>
    if h : y.1 ∈ U then (e.symm (⟨y.1, h⟩, y.2)).val
    else Classical.choice (hNonempty.mpr ⟨y⟩) with hFinv
  have hmap_source : ∀ ⦃x : TD⦄, x ∈ πTop.hom ⁻¹' U → Fto x ∈ U ×ˢ Set.univ := by
    intro x hx
    have hx' : πTop.hom x ∈ U := hx
    rw [hFto]
    dsimp only
    rw [dite_eq_left hx']
    exact ⟨(e ⟨x, hx'⟩).1.property, Set.mem_univ _⟩
  have hmap_target : ∀ ⦃y : TZ × F⦄, y ∈ U ×ˢ Set.univ → Finv y ∈ πTop.hom ⁻¹' U := by
    intro y hy
    have h1 : y.1 ∈ U := hy.1
    have hproj : πTop.hom (e.symm (⟨y.1, h1⟩, y.2)).val = y.1 := by
      have hs := heVal (e.symm (⟨y.1, h1⟩, y.2))
      rw [e.apply_symm_apply] at hs
      exact hs.symm
    rw [hFinv]
    dsimp only
    rw [dite_eq_left h1, Set.mem_preimage, hproj]
    exact h1
  have hleft_inv : ∀ ⦃x : TD⦄, x ∈ πTop.hom ⁻¹' U → Finv (Fto x) = x := by
    intro x hx
    have hx' : πTop.hom x ∈ U := hx
    rw [hFto, hFinv]
    dsimp only
    rw [dite_eq_left hx']
    rw [dite_eq_left (e ⟨x, hx'⟩).1.property]
    show (e.symm (e ⟨x, hx'⟩)).val = x
    rw [e.symm_apply_apply]
  have hright_inv : ∀ ⦃y : TZ × F⦄, y ∈ U ×ˢ Set.univ → Fto (Finv y) = y := by
    intro y hy
    have h1 : y.1 ∈ U := hy.1
    have hproj : πTop.hom (e.symm (⟨y.1, h1⟩, y.2)).val = y.1 := by
      have hs := heVal (e.symm (⟨y.1, h1⟩, y.2))
      rw [e.apply_symm_apply] at hs
      exact hs.symm
    have hmem : πTop.hom (e.symm (⟨y.1, h1⟩, y.2)).val ∈ U := by
      rw [hproj]
      exact h1
    rw [hFto, hFinv]
    dsimp only
    rw [dite_eq_left h1, dite_eq_left hmem]
    show (Prod.mk ((e (e.symm (⟨y.1, h1⟩, y.2))).1 : TZ)
      (e (e.symm (⟨y.1, h1⟩, y.2))).2) = y
    rw [e.apply_symm_apply]
  have hcont_to : ContinuousOn Fto (πTop.hom ⁻¹' U) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEq : Set.domRestrict (πTop.hom ⁻¹' U) Fto =
        fun x : πTop.hom ⁻¹' U => (((e x).1 : TZ), (e x).2) := by
      funext x
      rw [hFto]
      dsimp only [Set.domRestrict]
      split_ifs with h
      · rfl
      · exact absurd (Set.mem_preimage.mp x.property) h
    rw [hEq]
    exact Continuous.prodMk
      (continuous_subtypeVal.comp (continuous_fst.comp e.continuous))
      (continuous_snd.comp e.continuous)
  have hcont_inv : ContinuousOn Finv (U ×ˢ Set.univ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEq : Set.domRestrict (U ×ˢ Set.univ) Finv =
        fun y : U ×ˢ Set.univ => (e.symm (⟨y.val.1, y.property.1⟩, y.val.2)).val := by
      funext y
      rw [hFinv]
      dsimp only [Set.domRestrict]
      rw [dite_eq_left y.property.1]
    rw [hEq]
    exact continuous_subtypeVal.comp (e.symm.continuous.comp
      (Continuous.prodMk
        (Continuous.subtype_mk (continuous_fst.comp continuous_subtypeVal)
          (fun y : U ×ˢ Set.univ => y.property.1))
        (continuous_snd.comp continuous_subtypeVal)))
  have hopen_source : IsOpen (πTop.hom ⁻¹' U) := IsOpen.preimage πTop.hom.continuous hOpen
  have hopen_target : IsOpen (U ×ˢ (Set.univ : Set F)) := hOpen.prod isOpen_univ
  have hproj : ∀ p ∈ πTop.hom ⁻¹' U, (Fto p).1 = πTop.hom p := by
    intro p hp
    have hp' : πTop.hom p ∈ U := hp
    rw [hFto]
    dsimp only
    rw [dite_eq_left hp']
    exact heVal ⟨p, hp'⟩
  exact ⟨Bundle.Trivialization.mk
    (OpenPartialHomeomorph.mk
      (PartialHomeomorph.mk
        (PartialEquiv.mk Fto Finv (πTop.hom ⁻¹' U) (U ×ˢ Set.univ)
          hmap_source hmap_target hleft_inv hright_inv)
        hcont_to hcont_inv)
      hopen_source hopen_target)
    U hOpen rfl rfl hproj, rfl⟩

end HodgeAtoms
