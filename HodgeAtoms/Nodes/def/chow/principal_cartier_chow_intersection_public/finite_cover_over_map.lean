module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.finite_surjective_scheme_cover_dm_stack
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.finite_cover_push_surjective
import HodgeAtoms.Nodes.«def».chow.refined_gysin_proper_public.proper_base_change
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.vanishes_on_normalization_principal_divisor.finite_cover_compose_finite_surjective_morphism
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.vanishes_on_normalization_principal_divisor.integral_dm_stack_finite_scheme_cover
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.scheme_stack_hom_representation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.codimension_one_open.atlas_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.scheme_proper_of_stack_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition

/-! # Finite scheme covers over a proper morphism of stacks -/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The stack over `B` of a scheme over `B`. -/
local notation "stackOf" Z => StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (Over.hom Z)))

/-- The base change of a finite surjective scheme cover `T → D` to a scheme `T'` over `D` is a
scheme `S`, finite and surjective over `T'`, in a 2-Cartesian square. -/
private theorem exists_baseChange_finiteSurjectiveCover {B : Scheme.{u}} {D : StackOver B}
    {T : Over B} {p : StackOver.Hom (stackOf T) D}
    (h : IsFiniteSurjectiveSchemeCoverDMStack D T p) {T' : Scheme.{u}}
    (a : StackInGroupoids.Hom (schemeStack T') D.X) :
    ∃ (S : Scheme.{u}) (ν : S ⟶ T') (v : S ⟶ T.left), IsFinite ν ∧ Surjective ν ∧
      IsTwoCartesian (schemeStackMap v) (schemeStackMap ν) p.left a := by
  obtain ⟨R, -, S, e, hfin⟩ := h.2.2.2.2.2.2.1.2.2 T' a
  obtain ⟨R', hR'⟩ := h.2.2.2.2.2.2.2.2.2 T' a
  obtain ⟨π, hπ⟩ := (representation_invariance (P := HoldsViaSome @Surjective)
    (Or.inr (Or.inl rfl)) R' R).mp hR'
  let ν : S ⟶ T' := yoneda.preimage (e.hom ≫ R.toBase)
  have hν : Surjective ν := by
    have hcomp : yoneda.preimage (π.a ≫ e.inv) ≫ ν = yoneda.preimage (π.a ≫ R.toBase) := by
      apply yoneda.map_injective
      simp only [ν, Functor.map_comp, Functor.map_preimage, Category.assoc,
        Iso.inv_hom_id_assoc]
    have : Surjective (yoneda.preimage (π.a ≫ e.inv) ≫ ν) := hcomp ▸ hπ
    exact Surjective.of_comp (yoneda.preimage (π.a ≫ e.inv)) ν
  have hsq := spaceRep_isTwoCartesian p.left a R e
  obtain ⟨v, hv, -⟩ := schemeStackHom_representation (T := S) (B := T.left)
    ((HodgeAtoms.Stack.ofPresheafHom e.hom :
        (schemeStack S).toSchPseudofunctor ⟶
          CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space) ≫
      R.bicategoricalEquivalence.hom ≫
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left a)
  refine ⟨S, ν, v, hfin, hν, ?_⟩
  rw [← hv]
  exact hsq

/-- Reassociate the target of an isomorphism of morphisms of pseudofunctors. -/
private theorem nonempty_iso_comp_assoc {A₁ A₂ A₃ A₄ : SchPseudofunctor.{u}} {x : A₁ ⟶ A₄}
    (a : A₁ ⟶ A₂) (b : A₂ ⟶ A₃) (c : A₃ ⟶ A₄) (h : Nonempty (x ≅ a ≫ (b ≫ c))) :
    Nonempty (x ≅ (a ≫ b) ≫ c) :=
  h.map (· ≪≫ (α_ a b c).symm)

/-- Isomorphic objects of a stack over `B` have the same structure map. -/
private theorem str_eq_of_iso {B : Scheme.{u}} (D : StackOver B) {T : Scheme.{u}}
    {x y : D.X.toSchPseudofunctor.obj (.mk (op T))} (e : x ≅ y) : D.str x = D.str y :=
  hom_eq (yoneda.obj B) (T := T) (((StackOver.toOver D).hom.app (.mk (op T))).toFunctor.map e.hom)

/-- Let `f : D' → D` be a proper morphism of separated finite-type Deligne–Mumford stacks over a
field. There are finite surjective scheme covers `p : T → D` and `u : S → D'` and a proper map of
schemes `v : S → T` over the field with `p ∘ v` isomorphic to `f ∘ u`. -/
theorem exists_finiteSurjectiveCovers_over_proper {K : Type u} [Field K]
    {D D' : StackOver (Spec (CommRingCat.of K))}
    (hD : IsSeparatedDMFiniteType D) (hD' : IsSeparatedDMFiniteType D')
    (f : StackOver.Hom D' D) (hf : IsProperMorphismDMStacks hD' hD f) :
    ∃ (T S : Over (Spec (CommRingCat.of K))) (p : StackOver.Hom (stackOf T) D)
      (u : StackOver.Hom (stackOf S) D') (v : S ⟶ T),
      IsFiniteSurjectiveSchemeCoverDMStack D T p ∧
      IsFiniteSurjectiveSchemeCoverDMStack D' S u ∧ IsProper v.left ∧
      Nonempty (@Iso ((schemeStack S.left).toSchPseudofunctor ⟶ D.X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        ((schemeStackMap v.left).vcomp p.left) (u.left.vcomp f.left)) := by
  obtain ⟨T, p, hp⟩ := integralDMStack_exists_finiteSchemeCover D hD.1 hD.2.1 hD.2.2
  obtain ⟨T', p', hp'⟩ := integralDMStack_exists_finiteSchemeCover D' hD'.1 hD'.2.1 hD'.2.2
  obtain ⟨S, ν, v, hfin, hsurj, hsq⟩ :=
    exists_baseChange_finiteSurjectiveCover hp (p'.left.vcomp f.left)
  have : IsSeparated T.hom := hp.2.2.2.1
  have : LocallyOfFiniteType T.hom := hp.2.2.2.2.1
  have : QuasiCompact T.hom := hp.2.2.2.2.2.1
  have : IsSeparated T'.hom := hp'.2.2.2.1
  have : LocallyOfFiniteType T'.hom := hp'.2.2.2.2.1
  have : QuasiCompact T'.hom := hp'.2.2.2.2.2.1
  let N : Over (Spec (CommRingCat.of K)) := Over.mk (ν ≫ T'.hom)
  have hNs : IsSeparated N.hom := inferInstanceAs (IsSeparated (ν ≫ T'.hom))
  have hNf : LocallyOfFiniteType N.hom := inferInstanceAs (LocallyOfFiniteType (ν ≫ T'.hom))
  have hNq : QuasiCompact N.hom := inferInstanceAs (QuasiCompact (ν ≫ T'.hom))
  have hT : IsSeparatedDMFiniteType (stackOf T) := schemeStackOver_dm_ft T
  have hT' : IsSeparatedDMFiniteType (stackOf T') := schemeStackOver_dm_ft T'
  have hN : IsSeparatedDMFiniteType (stackOf N) := schemeStackOver_dm_ft N
  have hu := finiteCover_composeFiniteSurjectiveMorphism D' T' p' hp' N ν hNs hNf hNq hfin
    ((surjective_iff ν).mp hsurj) rfl
  obtain ⟨cell⟩ := hsq.twoCell
  have hv : v ≫ T.hom = ν ≫ T'.hom := by
    let x : (schemeStack S).toSchPseudofunctor.obj (.mk (op S)) :=
      show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩
    have h₁ := str_eq_of_iso D ((Cat.Hom.toNatIso
      (Pseudofunctor.StrongTrans.isoApp cell ⟨op S⟩)).app x)
    have h₂ := p.str_app S (((schemeStackMap v).app ⟨op S⟩).toFunctor.obj x)
    have h₃ := f.str_app S ((p'.left.app ⟨op S⟩).toFunctor.obj
      (((schemeStackMap ν).app ⟨op S⟩).toFunctor.obj x))
    have h₄ := p'.str_app S (((schemeStackMap ν).app ⟨op S⟩).toFunctor.obj x)
    have h₅ : (𝟙 S ≫ v) ≫ T.hom = (𝟙 S ≫ ν) ≫ T'.hom := h₂.symm.trans (h₁.trans (h₃.trans h₄))
    simpa only [Category.id_comp] using h₅
  let w : N ⟶ T := Over.homMk v hv
  refine ⟨T, N, p, _, w, hp, hu, ?_, ?_⟩
  · let _ : S.Over (Spec (CommRingCat.of K)) := ⟨N.hom⟩
    let _ : T.left.Over (Spec (CommRingCat.of K)) := ⟨T.hom⟩
    let vS : StackOver.Hom (stackOf N) (stackOf T) := StackOver.Hom.mk' (schemeStackMap v) (by
      intro Q x
      exact (Category.assoc x.down.as v T.hom).trans (congrArg (x.down.as ≫ ·) hv))
    let νS : StackOver.Hom (stackOf N) (stackOf T') := StackOver.Hom.mk' (schemeStackMap ν) (by
      intro Q x
      exact Category.assoc x.down.as ν T'.hom)
    let c : StackOver.Hom (stackOf T') D := (show (stackOf T').toOver ⟶ D.toOver from
      (show (stackOf T').toOver ⟶ D'.toOver from p') ≫ (show D'.toOver ⟶ D.toOver from f))
    have hc : IsProperMorphismDMStacks hT' hD c :=
      dmStackProperComposition hT' hD' hD p' f (finiteSurjectiveCover_isProper hp' hT' hD') hf
    have hsq' : IsTwoCartesian νS.left vS.left c.left p.left := isTwoCartesian_swap hsq
    exact schemeProper_of_stackProper v hN hT vS rfl
      (isProperMorphismDMStacks_of_isTwoCartesian hT' hD hN hT hc hsq')
  · exact nonempty_iso_comp_assoc (schemeStackMap ν) p'.left f.left ⟨cell⟩

end HodgeAtoms.Stack
