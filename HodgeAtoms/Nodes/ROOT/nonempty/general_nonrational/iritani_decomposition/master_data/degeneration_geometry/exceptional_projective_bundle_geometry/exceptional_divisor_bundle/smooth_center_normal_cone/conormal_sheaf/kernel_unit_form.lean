module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

open CategoryTheory Limits AlgebraicGeometry
open scoped AlgebraicGeometry

@[expose] public section

universe u

/-- The old form of the conormal sheaf: for a closed immersion `i : Z ⟶ X`, the canonical
isomorphism of `C_{Z/X} = i^* I` with the pullback along `i` of the kernel of the unit
`η : 𝒪_X ⟶ i_* i^* 𝒪_X` of the pullback-pushforward adjunction. It is `i^*` of the isomorphism
`ker η ≅ I` whose composite with the inclusion `I ⟶ 𝒪_X` is the kernel inclusion. -/
@[blueprint "conormal_sheaf_kernel_unit_form"]
noncomputable def HodgeAtoms.conormalSheafKernelUnitIso {X Z : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] :
    Iso (C := Z.Modules) i.conormal.obj ((Scheme.Modules.pullback i).obj
      (kernel ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
        (SheafOfModules.unit X.ringCatSheaf)))) := by
  set η := (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
    (SheafOfModules.unit X.ringCatSheaf) with hη
  -- `η` followed by `i_*` of `i^* 𝒪_X ≅ 𝒪_Z` is "apply `i` on sections".
  have η_comp : η ≫ (Scheme.Modules.pushforward i).map (Scheme.Modules.pullbackObjUnitIso i).hom =
      SheafOfModules.unitToPushforwardObjUnit i.toRingCatSheafHom := by
    rw [hη, ← Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom,
      Adjunction.homEquiv_unit]
    rfl
  have sheafι_comp : i.ker.sheafι ≫ η = 0 := by
    rw [← cancel_mono ((Scheme.Modules.pushforward i).map
      (Scheme.Modules.pullbackObjUnitIso i).hom), zero_comp]
    erw [Category.assoc, η_comp]
    apply SheafOfModules.Hom.ext
    apply PresheafOfModules.Hom.ext
    funext U
    ext t
    have ht := i.ker.sheafι_app_mem U.unop t
    exact (Scheme.Hom.mem_ker_sections_iff i).1 ht
  have ι_mem : ∀ (U : X.Opens) (s : Γ(kernel η, U)),
      Scheme.Modules.Hom.app (kernel.ι η) U s ∈ i.ker.sections U := by
    have h : kernel.ι η ≫ η ≫ (Scheme.Modules.pushforward i).map
        (Scheme.Modules.pullbackObjUnitIso i).hom = 0 := by
      rw [kernel.condition_assoc, zero_comp]
    erw [η_comp] at h
    intro U s
    apply (Scheme.Hom.mem_ker_sections_iff i).2
    have h2 := congr_arg (fun f => Scheme.Modules.Hom.app f U s) h
    exact h2
  let e : kernel η ≅ i.ker.sheaf :=
    { hom := i.ker.sheafLift (kernel.ι η) ι_mem
      inv := kernel.lift η i.ker.sheafι sheafι_comp
      hom_inv_id := by
        rw [← cancel_mono (kernel.ι η), Category.assoc, kernel.lift_ι,
          Scheme.IdealSheafData.sheafLift_ι, Category.id_comp]
      inv_hom_id := by
        rw [← cancel_mono i.ker.sheafι]
        erw [Category.assoc, Scheme.IdealSheafData.sheafLift_ι, kernel.lift_ι, Category.id_comp] }
  exact i.conormalObjIsoPullbackKer ≪≫ ((Scheme.Modules.pullback i).mapIso e).symm

end
