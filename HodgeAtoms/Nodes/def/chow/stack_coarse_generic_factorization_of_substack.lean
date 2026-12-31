module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».chow.closed_substack_point_generic_of_atlas_closure
import HodgeAtoms.Nodes.«def».chow.coarse_space_point_generic_of_obj
import HodgeAtoms.Nodes.«def».chow.presheaf_open_immersion_lift_generic
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen_properties

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- The coarse image of a reduced object of the substack over the generic point factors through the
spectrum of the function field of the selected dense affine open. -/
@[blueprint "stack_coarse_generic_factorization_of_substack"]
theorem coarseGenericFactorization_of_substack {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B]
    [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X) (ξ : StackPoints X.X)
    (hξ : ∃ (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) W.W.toStack),
      IsRepresentableWith (HoldsViaSome @Etale) t ∧
      IsRepresentableWith (HoldsViaSome @Surjective) t ∧
      closure {ξ} = Set.range (StackPoints.ofScheme
        (t.vcomp (ClosedSubstack.inclusionOver X W.W).left))) :
    let c := selectedCoarseDenseAffineOpen X W
    let V := c.2.2.1
    letI : IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
    let i := (ClosedSubstack.inclusionOver X W.W).left
    ∀ (T : Scheme.{u}) (x : W.W.toStack.toSchPseudofunctor.obj (.mk (op T))),
      IsReduced T →
      (∀ t : T, StackPoints.ofObj ((i.app (.mk (op T))).toFunctor.obj x) t = ξ) →
      ∃ g : T ⟶ Spec V.functionField,
        c.2.2.2.1.app (op T) (g ≫ V.fromSpecStalk (genericPoint V)) =
          pt c.1.left.obj ((c.2.1.left.app (.mk (op T))).toFunctor.obj x) := by
  dsimp only
  intro T x _ hx
  let c := selectedCoarseDenseAffineOpen X W
  let V := c.2.2.1
  let _ : IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
  let m := pt c.1.left.obj ((c.2.1.left.app (.mk (op T))).toFunctor.obj x)
  let properties := c.2.2.2.2
  obtain ⟨U, a, ha, hs, hclosure⟩ := hξ
  have hpts (t : T) :
      IsGenericPoint (Points.map (yonedaEquiv.symm m) (schemePoint T t)) Set.univ := by
    have ht := W.W.point_generic_of_atlas_closure X ξ a ha hs hclosure x t (hx t)
    exact coarseSpace_point_generic_of_obj (W.W.toStackOver X) properties.1 properties.2.1
      properties.2.2.1 c.1.left c.2.1.left properties.2.2.2.1 x t ht
  obtain ⟨f, hf, hgen⟩ := presheafOpenImmersion_lift_generic c.2.2.2.1
    properties.2.2.2.2.2.1 (yonedaEquiv.symm m) hpts
  have hfactor : ∃ g : T ⟶ Spec V.functionField, g ≫ V.fromSpecStalk (genericPoint V) = f := by
    let _ : IsAffine V := (selectedCoarseDenseAffineOpen_properties X W).1
    let _ : Nonempty (⊤ : V.Opens) := ⟨⟨genericPoint V, trivial⟩⟩
    let _ : IsFractionRing Γ(V, ⊤) V.functionField :=
      functionField_isFractionRing_of_isAffineOpen V ⊤ (isAffineOpen_top V)
    have hu : ∀ a : nonZeroDivisors Γ(V, ⊤), IsUnit (f.appTop.hom a) := by
      intro a
      apply T.toRingedSpace.isUnit_of_isUnit_germ
      intro t ht
      apply (T.mem_basicOpen _ t ht).mp
      rw [← f.preimage_basicOpen_top]
      change f t ∈ V.basicOpen (a : Γ(V, ⊤))
      rw [hgen t]
      exact (V.mem_basicOpen _ _ trivial).mpr
        (isUnit_iff_ne_zero.mpr fun ha =>
          (mem_nonZeroDivisors_iff_ne_zero.mp a.property)
            ((V.germToFunctionField_injective ⊤) (ha.trans (map_zero _).symm)))
    let l : V.functionField →+* Γ(T, ⊤) := IsLocalization.lift hu
    refine ⟨T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom l), ?_⟩
    apply (cancel_mono V.toSpecΓ).mp
    have hl : V.presheaf.germ ⊤ (genericPoint V) trivial ≫ CommRingCat.ofHom l = f.appTop := by
      ext a
      exact DFunLike.congr_fun (IsLocalization.lift_comp hu) a
    calc
      (T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom l)) ≫ V.fromSpecStalk (genericPoint V) ≫
          V.toSpecΓ =
          T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom l) ≫
            Spec.map (V.presheaf.germ ⊤ (genericPoint V) trivial) := by
              rw [Category.assoc, V.fromSpecStalk_toSpecΓ]
      _ = T.toSpecΓ ≫ Spec.map f.appTop := by
        rw [← Spec.map_comp]
        exact congrArg (fun k : Γ(V, ⊤) ⟶ Γ(T, ⊤) => T.toSpecΓ ≫ Spec.map k) hl
      _ = f ≫ V.toSpecΓ := (Scheme.toSpecΓ_naturality f).symm
  obtain ⟨g, hg⟩ := hfactor
  refine ⟨g, ?_⟩
  rw [hg]
  simpa only [yonedaEquiv_comp, yonedaEquiv_yoneda_map, Equiv.apply_symm_apply]
    using congrArg yonedaEquiv hf

end HodgeAtoms.Stack
