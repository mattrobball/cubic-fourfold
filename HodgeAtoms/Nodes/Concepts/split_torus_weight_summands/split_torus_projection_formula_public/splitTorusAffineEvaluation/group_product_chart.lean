module

public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProduct
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProjectionPseudofunctor
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_presheaf_restriction
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusAffineEvaluation.group_product_section_pair
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusAffineEvaluation.group_product_chart_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.two_cartesian_etale_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_precomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.scheme_stack_hom_representation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.comparison_exists_unique.pullback_exists

/-!
# The étale chart `G ×_S U` of `G ×_S Y`

For a scheme chart `U` of `Y`, the scheme `G ×_S U` is an étale chart of `G ×_S Y` and carries a
cartesian section pair over `U`, whose component is the second projection.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- An isomorphism of algebraic spaces, followed by an étale chart, is an étale chart. -/
private theorem isEtale_precomp_algSpaceIso {X : StackInGroupoids.{u}} {A B : AlgSpace.{u}}
    (e : A ≅ B) (v : StackInGroupoids.Hom (ofAlgSpace B) X)
    (hv : IsRepresentableWith (HoldsViaSome @Etale) v) :
    IsRepresentableWith (HoldsViaSome @Etale)
      (Pseudofunctor.StrongTrans.vcomp (ofPresheafHom e.hom.hom) v) := by
  have h1 : ∀ (T : Scheme.{u}ᵒᵖ) (y : A.obj.obj T),
      e.inv.hom.app T (e.hom.hom.app T y) = y := fun T y =>
    congrArg (fun k : A ⟶ A => k.hom.app T y) e.hom_inv_id
  have h2 : ∀ (T : Scheme.{u}ᵒᵖ) (y : B.obj.obj T),
      e.hom.hom.app T (e.inv.hom.app T y) = y := fun T y =>
    congrArg (fun k : B ⟶ B => k.hom.app T y) e.inv_hom_id
  let k : StackInGroupoids.Hom (ofAlgSpace A) (ofAlgSpace B) := ofPresheafHom e.hom.hom
  have hk : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.IsFiberwiseEquiv k := by
    rw [TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro T
    exact (CategoryTheory.Equivalence.mk (k.app ⟨op T⟩).toFunctor
      ((ofPresheafHom e.inv.hom).app ⟨op T⟩).toFunctor
      (NatIso.ofComponents
        (fun x => eqToIso (ULift.ext (Discrete.ext (h1 (op T) x.down.as).symm)))
        (fun _ => Discrete.hom_eq))
      (NatIso.ofComponents (fun x => eqToIso (ULift.ext (Discrete.ext (h2 (op T) x.down.as))))
        (fun _ => Discrete.hom_eq))).isEquivalence_functor
  exact IsRepresentableWith.precomp_fiberwiseEquiv k hk v hv

/-- Over a scheme chart `U` of `Y`, the scheme `G ×_S U` is an étale chart of `G ×_S Y`: its
`G`-coordinate is the first projection, and the second projection is part of a cartesian section
pair over `U`. -/
theorem exists_groupProduct_chart {S : Scheme.{u}} (G : Over S) (Y : StackOver S)
    (hY : IsDeligneMumford Y.X) (hP : IsDeligneMumford (groupSchemeActionProduct G Y).X)
    (V : AlgebraicSpaceEtaleObject Y.X.toSchPseudofunctor) {U : Scheme.{u}}
    (e : V.V ≅ AlgSpace.ofScheme.obj U) :
    ∃ (f : U ⟶ S)
      (w : (ofAlgSpace (AlgSpace.ofScheme.obj (pullback G.hom f))).toSchPseudofunctor.StrongTrans
        (groupSchemeActionProduct G Y).X.toSchPseudofunctor)
      (hw : IsRepresentableWith (HoldsViaSome @Etale) w)
      (s : (sectionPairPresheaf (groupSchemeActionProjectionPseudofunctor G Y) V hY hP).obj
        (op ⟨AlgSpace.ofScheme.obj (pullback G.hom f), w, hw⟩)),
      s.1 = AlgSpace.ofScheme.map (pullback.snd G.hom f) ≫ e.inv ∧
      (∀ (B : Scheme.{u}ᵒᵖ) (q : B.unop ⟶ pullback G.hom f),
        ((w.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk q))).fst.down.as =
          q ≫ pullback.fst G.hom f) ∧
      ∀ W : AlgebraicSpaceEtaleObject (groupSchemeActionProduct G Y).X.toSchPseudofunctor,
        Function.Bijective (fun a : W ⟶ ⟨AlgSpace.ofScheme.obj (pullback G.hom f), w, hw⟩ =>
          (sectionPairPresheaf (groupSchemeActionProjectionPseudofunctor G Y) V hY hP).map a.op
            s) := by
  let a : StackInGroupoids.Hom (schemeStack U) Y.X :=
    Pseudofunctor.StrongTrans.vcomp (ofPresheafHom e.inv.hom) V.v
  obtain ⟨f, hf, -⟩ := schemeStackHom_representation
    (Pseudofunctor.StrongTrans.vcomp a Y.toBase : StackInGroupoids.Hom (schemeStack U)
      (schemeStack S))
  have hbase : ∀ (B : Scheme.{u}ᵒᵖ) (y : B.unop ⟶ U),
      ((Y.toBase.app ⟨B⟩).toFunctor.obj
        ((a.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk y)))).down.as = y ≫ f := fun B y =>
    congrArg (fun F : StackInGroupoids.Hom (schemeStack U) (schemeStack S) =>
      ((F.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk y))).down.as) hf
  have he1 : ∀ (B : Scheme.{u}ᵒᵖ) (y : V.V.obj.obj B),
      e.inv.hom.app B (e.hom.hom.app B y) = y := fun B y =>
    congrArg (fun k : V.V ⟶ V.V => k.hom.app B y) e.hom_inv_id
  have he2 : ∀ (B : Scheme.{u}ᵒᵖ) (y : B.unop ⟶ U),
      e.hom.hom.app B (e.inv.hom.app B y) = y := fun B y =>
    congrArg (fun k : AlgSpace.ofScheme.obj U ⟶ AlgSpace.ofScheme.obj U => k.hom.app B y)
      e.inv_hom_id
  let j : AlgSpace.ofScheme.obj (pullback G.hom f) ⟶ V.V :=
    AlgSpace.ofScheme.map (pullback.snd G.hom f) ≫ e.inv
  let aG : (schemeStack (pullback G.hom f)).toSchPseudofunctor ⟶
      (schemeOverStack G).X.toSchPseudofunctor :=
    HodgeAtoms.schemeStackMap (pullback.fst G.hom f)
  let b : (schemeStack (pullback G.hom f)).toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor :=
    Pseudofunctor.StrongTrans.vcomp (ofPresheafHom j.hom) V.v
  let baseG : (schemeOverStack G).X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor :=
    (schemeOverStack G).toBase
  let baseY : Y.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor := Y.toBase
  let x₁ : (schemeStack (pullback G.hom f)).toSchPseudofunctor ⟶
    (schemeStack U).toSchPseudofunctor := HodgeAtoms.schemeStackMap (pullback.snd G.hom f)
  let x₂ : (schemeStack U).toSchPseudofunctor ⟶ (ofAlgSpace V.V).toSchPseudofunctor :=
    ofPresheafHom e.inv.hom
  let x₃ : (ofAlgSpace V.V).toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := V.v
  have hsq : ∀ (B : Scheme.{u}ᵒᵖ) (q : B.unop ⟶ pullback G.hom f),
      (((Pseudofunctor.StrongTrans.vcomp aG (schemeOverStack G).toBase).app ⟨B⟩).toFunctor.obj
        (ULift.up (Discrete.mk q))).down.as =
      (((Pseudofunctor.StrongTrans.vcomp b Y.toBase).app ⟨B⟩).toFunctor.obj
        (ULift.up (Discrete.mk q))).down.as := fun B q =>
    ((Category.assoc q _ _).trans ((congrArg (q ≫ ·) pullback.condition).trans
      (Category.assoc q _ _).symm)).trans (hbase B (q ≫ pullback.snd G.hom f)).symm
  let cB : ∀ B : LocallyDiscrete Scheme.{u}ᵒᵖ,
      ((Pseudofunctor.StrongTrans.vcomp aG (schemeOverStack G).toBase).app B).toFunctor ≅
        ((Pseudofunctor.StrongTrans.vcomp b Y.toBase).app B).toFunctor := fun B =>
    NatIso.ofComponents (fun x => eqToIso (ULift.ext (Discrete.ext (hsq B.as x.down.as))))
      (fun _ => Discrete.hom_eq)
  let c : aG ≫ baseG ≅ b ≫ baseY := by
    refine Pseudofunctor.StrongTrans.isoMk (fun B => ?_) ?_
    · exact Cat.Hom.isoMk (cB B)
    · intro B B' k
      ext x
      exact Discrete.hom_eq
  let w := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} baseG baseY aG b c
  have hwf : ∀ (B : Scheme.{u}ᵒᵖ) (q : B.unop ⟶ pullback G.hom f),
      ((w.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk q))).fst.down.as =
        q ≫ pullback.fst G.hom f := fun B q => rfl
  let d := TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u}
    baseG baseY aG b c
  have hb : b = Pseudofunctor.StrongTrans.vcomp
      (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.schemeStackMap (pullback.snd G.hom f))
        (ofPresheafHom e.inv.hom)) V.v :=
    congrArg (fun k => Pseudofunctor.StrongTrans.vcomp k V.v)
      (ofPresheafHom_comp_algSpace (A := AlgSpace.ofScheme.obj (pullback G.hom f))
        (B := AlgSpace.ofScheme.obj U) (C := V.V)
        (yoneda.map (pullback.snd G.hom f)) e.inv.hom)
  have ha : IsRepresentableWith (HoldsViaSome @Etale) a :=
    isEtale_precomp_algSpaceIso e.symm V.v V.isEtale
  have hcart := groupProduct_chart_isTwoCartesian G Y w (pullback.snd G.hom f) a
    (d ≪≫ eqToIso hb ≪≫ Bicategory.associator x₁ x₂ x₃)
    (fun B q q' h h' => pullback.hom_ext ((hwf B q).symm.trans (h.trans (hwf B q'))) h')
    (fun B t y h => ⟨pullback.lift t y (h.trans (hbase B y)),
      (hwf B _).trans (pullback.lift_fst t y (h.trans (hbase B y))),
      pullback.lift_snd t y (h.trans (hbase B y))⟩)
  have hw : IsRepresentableWith (HoldsViaSome @Etale) w :=
    isRepresentableWith_etale_of_twoCartesian (𝒱 := Y.X) (𝒲 := (groupSchemeActionProduct G Y).X)
      (pullback.snd G.hom f) (groupSchemeActionProjectionPseudofunctor G Y) w a ha hcart
  refine ⟨f, w, hw, ⟨j, d.symm⟩, rfl, hwf, ?_⟩
  refine groupProduct_sectionPair_cartesian G Y hY hP V _ _ ?_ ?_
  · intro B q q' h h'
    refine pullback.hom_ext ((hwf B q).symm.trans (h.trans (hwf B q'))) ?_
    have h2 := congrArg (e.hom.hom.app B) h'
    exact (he2 B (q ≫ pullback.snd G.hom f)).symm.trans
      (h2.trans (he2 B (q' ≫ pullback.snd G.hom f)))
  · intro B t y h
    have h1 : t ≫ G.hom = e.hom.hom.app B y ≫ f := by
      refine (h.trans ?_).trans (hbase B (e.hom.hom.app B y))
      exact (congrArg (fun z => ((Y.toBase.app ⟨B⟩).toFunctor.obj
        ((V.v.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk z)))).down.as) (he1 B y)).symm
    refine ⟨pullback.lift t (e.hom.hom.app B y) h1,
      (hwf B _).trans (pullback.lift_fst t (e.hom.hom.app B y) h1), ?_⟩
    exact (congrArg (e.inv.hom.app B) (pullback.lift_snd t (e.hom.hom.app B y) h1)).trans (he1 B y)

end HodgeAtoms.Stack
