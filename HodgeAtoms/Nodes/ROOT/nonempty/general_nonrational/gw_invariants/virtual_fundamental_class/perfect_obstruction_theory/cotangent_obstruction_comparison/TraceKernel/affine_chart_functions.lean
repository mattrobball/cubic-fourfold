module

public meta import HodgeAtoms.Blueprint.Attr
import TauCeti.AlgebraicGeometry.IdealSheaf.TensorProduct
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf
public import HodgeAtoms.Nodes.«def».c.square_zero_thickening
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.lisse_affine_chart_site
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object_sections

public section
open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
namespace HodgeAtoms.Stack
universe u

/-- A map on sheaf sections over charts on different sites is a square-zero
quotient when on regular functions it comes from a square-zero thickening
with affine ambient scheme. -/
theorem squareZero_affineChartSections {X Y : StackInGroupoids.{u}}
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    {A B : Scheme.{u}} [IsAffine B]
    (a : V.V ≅ AlgSpace.ofScheme.obj A) (b : U.V ≅ AlgSpace.ofScheme.obj B)
    (c : V.V ⟶ U.V) (k : A ⟶ B) (hk : AlgSpace.ofScheme.map k = a.inv ≫ c ≫ b.hom)
    (h : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening k)
    (r : (structureSheafCommRing Y.toSchPseudofunctor).obj.obj (op U) →+*
      (structureSheafCommRing X.toSchPseudofunctor).obj.obj (op V))
    (hr : ∀ s : globalFunctions U.V.obj,
      r ((toSheafify (etaleTopology Y.toSchPseudofunctor)
        (structurePresheaf Y.toSchPseudofunctor)).app (op U) s) =
      (toSheafify (etaleTopology X.toSchPseudofunctor)
        (structurePresheaf X.toSchPseudofunctor)).app (op V) (globalFunctionsMap c.hom s)) :
    Function.Surjective r ∧ ∀ x y, r x = 0 → r y = 0 → x * y = 0 := by
  have sh (Z : StackInGroupoids.{u}) : Presheaf.IsSheaf (etaleTopology Z.toSchPseudofunctor)
      (structurePresheaf Z.toSchPseudofunctor) :=
    Presheaf.isSheaf_of_isSheaf_comp _ _ (forget₂ CommRingCat.{u+1} RingCat.{u+1})
      (structurePresheaf_isSheaf Z)
  let u := ((isoSheafify _ (sh Y)).app (op U)).commRingCatIsoToRingEquiv
  let v := ((isoSheafify _ (sh X)).app (op V)).commRingCatIsoToRingEquiv
  let e := AlgSpace.toPresheaf.mapIso a
  let d := AlgSpace.toPresheaf.mapIso b
  let α := globalFunctionsEquivOfIso e
  let β := globalFunctionsEquivOfIso d
  have hy : yoneda.map k = e.inv ≫ c.hom ≫ d.hom :=
    (AlgSpace.ofScheme_map_hom k).symm.trans (congrArg (fun m => m.hom) hk)
  have eq (s : globalFunctions U.V.obj) : α (v.symm (r (u s))) = k.appTop.hom (β s) := by
    have H : r (u s) = v (globalFunctionsMap c.hom s) := hr s
    rw [H]
    refine (congrArg α (v.symm_apply_apply (globalFunctionsMap c.hom s))).trans ?_
    exact globalFunctionsEquivOfIso_naturality e d c.hom k hy s
  haveI : IsClosedImmersion k := h.1
  constructor
  · intro y
    obtain ⟨z,hz⟩ := (IsClosedImmersion.isAffine_surjective_of_isAffine k).2 (α (v.symm y))
    obtain ⟨s,rfl⟩ := β.surjective z
    exact ⟨u s, v.symm.injective (α.injective ((eq s).trans hz))⟩
  have mem (s : globalFunctions U.V.obj) (hs : r (u s) = 0) : β s ∈ k.ker.sections ⊤ := by
    apply (Scheme.Hom.mem_ker_sections_iff k).mpr
    exact (eq s).symm.trans (by rw [hs]; exact (congrArg α (map_zero v.symm)).trans (map_zero α))
  intro x y
  obtain ⟨s,rfl⟩ := u.surjective x
  obtain ⟨t,rfl⟩ := u.surjective y
  intro hs ht
  have hm := Scheme.IdealSheafData.mul_mem_sections_mul (mem s hs) (mem t ht)
  rw [← pow_two, h.2] at hm
  have hst : β s * β t = 0 := by simpa using hm
  have hz : s * t = 0 := β.injective ((map_mul β s t).trans (hst.trans (map_zero β).symm))
  exact (map_mul u s t).symm.trans ((congrArg u hz).trans (map_zero u))
end HodgeAtoms.Stack
