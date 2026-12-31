module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_coordinate_data
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.associated_local_data
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.section_pair_cover_refinement_of_cover

public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_common_pair.api
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_pair_basis
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.section_pair_functor

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- Sections of a module on the small étale site agree if their restrictions along all arrows of a covering sieve from affine scheme charts agree. -/
theorem frameAffineSieveExt
    {Y : StackInGroupoids.{0}} (F : DifferentialStackModules Y)
    (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (T : Sieve W) (hT : T ∈ etaleTopology Y.toSchPseudofunctor W)
    (x y : F.val.obj (op W))
    (he : ∀ (A : FrameSchemeChart Y) (d : A.obj ⟶ W), T d →
      F.val.map d.op x = F.val.map d.op y) : x = y := by
  let J := etaleTopology Y.toSchPseudofunctor
  let O := structureSheafCommRing Y.toSchPseudofunctor
  let G := (SheafOfModules.toSheaf (ringCatSheaf O) ⋙
    sheafCompose J (forget AddCommGrpCat.{1})).obj F
  have hs := ((isSheaf_iff_isSheaf_of_type _ _).mp G.property).isSeparated
  refine (hs T hT).ext (t₁ := x) (t₂ := y) ?_
  intro V d hd
  refine (hs _ ((frameSchemeChartsDense Y).is_cover V)).ext
    (t₁ := F.val.map d.op x) (t₂ := F.val.map d.op y) ?_
  rintro B f ⟨⟨A,l,m,hm⟩⟩
  change l ≫ m = f at hm
  subst f
  change F.val.map (l ≫ m).op (F.val.map d.op x) = F.val.map (l ≫ m).op (F.val.map d.op y)
  rw [op_comp,F.val.map_comp_apply,F.val.map_comp_apply]
  have h := he A (m ≫ d) (T.downward_closed hd m)
  rw [op_comp,F.val.map_comp_apply,F.val.map_comp_apply] at h
  exact congrArg (fun z => F.val.map l.op z) h

set_option backward.isDefEq.respectTransparency false in
/-- Section identifications compatible with restriction and refinement of the target chart are independent of the chosen section pair when the stack is over a scheme. -/
theorem framePairIndependent
    {X Y : StackInGroupoids.{0}} {S : Scheme.{0}} (q : StackInGroupoids.Hom X (schemeStack S))
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (g : StackInGroupoids.Hom Y X) (F : DifferentialStackModules Y)
    (B : FrameSchemeChart Y → Type*) (res : ∀ {W W' : FrameSchemeChart Y},
      (W'.obj ⟶ W.obj) → B W → B W')
    (e : ∀ (W : FrameSchemeChart Y) (U : FrameSchemeChart X),
      (sectionPairPresheaf g U.obj hX hY).obj (op W.obj) → (F.val.obj (op W.obj) ≃ B W))
    (hr : ∀ (W W' : FrameSchemeChart Y) (d : W'.obj ⟶ W.obj) (U : FrameSchemeChart X) s x,
      e W' U ((sectionPairPresheaf g U.obj hX hY).map d.op s) (F.val.map d.op x) =
        res (W := W) (W' := W') d (e W U s x))
    (hc : ∀ (W : FrameSchemeChart Y) (A U : FrameSchemeChart X) (a : A.obj ⟶ U.obj) r x,
      e W U (((sectionPairFunctor g hX hY).map a).hom.app (op W.obj) r) x = e W A r x)
    (W : FrameSchemeChart Y) (U V : FrameSchemeChart X) s t x :
    e W U s x = e W V t x := by
  obtain ⟨T,hT,ht⟩ := frameAffineCommonPair q hX hY g U V W.obj s t
  apply (e W V t).symm.injective
  rw [Equiv.symm_apply_apply]
  refine frameAffineSieveExt F W.obj T hT _ _ ?_
  intro A d hd
  obtain ⟨C,a,b,r,ha,hb⟩ := ht d hd
  apply (e A C r).injective
  rw [← hc A C V b r, hb, hr, Equiv.apply_symm_apply, ← hr W A d U s,
    ← ha, hc]

end HodgeAtoms
