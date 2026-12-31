module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_over
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.scheme_stack_hom_representation
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.two_fibre_product_atlas_comparison_smooth_surj
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_precomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.atlas_str_vcomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_pullback_space_rep

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

universe u

/-- A space atlas `c : V ⟶ X` of a stack, read on a scheme `W` representing `V`, is still
representable with the same property. -/
theorem isRepresentableWith_vcomp_yonedaIso {X : StackInGroupoids.{u}} {V : AlgSpace.{u}}
    (c : (ofAlgSpace V).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor) {W : Scheme.{u}}
    (e : yoneda.obj W ≅ AlgSpace.toPresheaf.obj V) {P : BaseHomProperty.{u}}
    (hc : IsRepresentableWith P c) :
    IsRepresentableWith P (F := (schemeStack W).toSchPseudofunctor) (G := X.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.vcomp
        (G := (ofAlgSpace V).toSchPseudofunctor)
        (F := (schemeStack W).toSchPseudofunctor)
        (Pseudofunctor.ofPresheafMap.{u + 1} e.hom) c) := by
  let ee : StackInGroupoids.Hom (schemeStack W) (ofAlgSpace V) :=
    Pseudofunctor.ofPresheafMap.{u + 1} e.hom
  have hee : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.IsFiberwiseEquiv ee := by
    refine (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff ee).mpr
      fun T => ?_
    have thinV : ∀ (x y : (ofAlgSpace V).toSchPseudofunctor.obj ⟨op T⟩) (k l : x ⟶ y), k = l :=
      fun x y k l => by
        let x' : ULift.{u + 1} (Discrete ((AlgSpace.toPresheaf.obj V).obj (op T))) := x
        let y' : ULift.{u + 1} (Discrete ((AlgSpace.toPresheaf.obj V).obj (op T))) := y
        exact Subsingleton.elim (α := x'.down ⟶ y'.down) k l
    have thinW : ∀ (x y : (schemeStack W).toSchPseudofunctor.obj ⟨op T⟩) (k l : x ⟶ y), k = l :=
      fun x y k l => by
        let x' : ULift.{u + 1} (Discrete ((yoneda.obj W).obj (op T))) := x
        let y' : ULift.{u + 1} (Discrete ((yoneda.obj W).obj (op T))) := y
        exact Subsingleton.elim (α := x'.down ⟶ y'.down) k l
    let F : (schemeStack W).toSchPseudofunctor.obj ⟨op T⟩ ⥤
        (ofAlgSpace V).toSchPseudofunctor.obj ⟨op T⟩ := (ee.app ⟨op T⟩).toFunctor
    let G : (ofAlgSpace V).toSchPseudofunctor.obj ⟨op T⟩ ⥤
        (schemeStack W).toSchPseudofunctor.obj ⟨op T⟩ :=
      ((Pseudofunctor.ofPresheafMap.{u + 1} e.inv).app ⟨op T⟩).toFunctor
    have hGF : ∀ x, G.obj (F.obj x) = x := fun x => by
      let x' : ULift.{u + 1} (Discrete ((yoneda.obj W).obj (op T))) := x
      have h : e.inv.app (op T) (e.hom.app (op T) x'.down.as) = x'.down.as :=
        congrArg (fun k => k.app (op T) x'.down.as) e.hom_inv_id
      exact congrArg (fun a => (⟨⟨a⟩⟩ : ULift.{u + 1}
        (Discrete ((yoneda.obj W).obj (op T))))) h
    have hFG : ∀ y, F.obj (G.obj y) = y := fun y => by
      let y' : ULift.{u + 1} (Discrete ((AlgSpace.toPresheaf.obj V).obj (op T))) := y
      have h : e.hom.app (op T) (e.inv.app (op T) y'.down.as) = y'.down.as :=
        congrArg (fun k => k.app (op T) y'.down.as) e.inv_hom_id
      exact congrArg (fun a => (⟨⟨a⟩⟩ : ULift.{u + 1}
        (Discrete ((AlgSpace.toPresheaf.obj V).obj (op T))))) h
    exact (CategoryTheory.Equivalence.mk F G
      (NatIso.ofComponents (fun x => eqToIso (hGF x).symm) (fun _ => thinW _ _ _ _))
      (NatIso.ofComponents (fun y => eqToIso (hFG y)) (fun _ => thinV _ _ _ _))).isEquivalence_functor
  exact IsRepresentableWith.precomp_fiberwiseEquiv ee hee c hc

/-- Pasting of a commutative square with a chart of one of its projections, in a bicategory. -/
theorem nonempty_comp_square_iso {C : Type*} [Bicategory C] {W R P X Z Y Q V : C}
    (ee : W ⟶ R) (c : R ⟶ P) (p₁ : P ⟶ X) (p₂ : P ⟶ Z) (f : X ⟶ Y) (g : Z ⟶ Y)
    (κ : p₁ ≫ f ≅ p₂ ≫ g) (r : R ⟶ Q) (q : Q ⟶ V) (b : V ⟶ Z)
    (e₂ : c ≫ p₂ ≅ r ≫ (q ≫ b)) (t : R ⟶ V) (τ : r ≫ q ≅ t) :
    Nonempty ((ee ≫ c) ≫ (p₁ ≫ f) ≅ (ee ≫ t) ≫ (b ≫ g)) :=
  ⟨α_ ee c _ ≪≫ Bicategory.whiskerLeftIso ee (Bicategory.whiskerLeftIso c κ ≪≫ (α_ c p₂ g).symm ≪≫
    Bicategory.whiskerRightIso e₂ g ≪≫ α_ r (q ≫ b) g ≪≫ Bicategory.whiskerLeftIso r (α_ q b g) ≪≫
    (α_ r q (b ≫ g)).symm ≪≫ Bicategory.whiskerRightIso τ (b ≫ g)) ≪≫ (α_ ee t _).symm⟩

/-- A map into a scheme stack which is isomorphic to a map of spaces followed by a map that is
induced by a scheme morphism is itself induced by the composite scheme morphism. -/
theorem eq_schemeStackMap_of_square_iso {P : SchemePresheaf.{u}} {W V S : Scheme.{u}}
    {Z : SchPseudofunctor.{u}} (e : yoneda.obj W ⟶ P) (t : P ⟶ yoneda.obj V) (s : W ⟶ V)
    (h : e ≫ t = yoneda.map s)
    (β : (schemeStack V).toSchPseudofunctor.StrongTrans Z)
    (g : Z.StrongTrans (schemeStack S).toSchPseudofunctor) (φ : V ⟶ S)
    (hβg : Pseudofunctor.StrongTrans.vcomp (F := (schemeStack V).toSchPseudofunctor) (G := Z)
      (H := (schemeStack S).toSchPseudofunctor) β g = schemeStackMap φ)
    (m : StackInGroupoids.Hom (schemeStack W) (schemeStack S))
    (i : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack W).toSchPseudofunctor) (G := (schemeStack S).toSchPseudofunctor)) m
      (Pseudofunctor.StrongTrans.vcomp (F := (schemeStack W).toSchPseudofunctor)
        (G := (schemeStack V).toSchPseudofunctor) (H := (schemeStack S).toSchPseudofunctor)
        (Pseudofunctor.StrongTrans.vcomp (F := (schemeStack W).toSchPseudofunctor)
          (G := Pseudofunctor.ofPresheaf.{u + 1} P) (H := (schemeStack V).toSchPseudofunctor)
          (Pseudofunctor.ofPresheafMap.{u + 1} e) (Pseudofunctor.ofPresheafMap.{u + 1} t))
        (Pseudofunctor.StrongTrans.vcomp (F := (schemeStack V).toSchPseudofunctor) (G := Z)
          (H := (schemeStack S).toSchPseudofunctor) β g))) :
    m = schemeStackMap (s ≫ φ) := by
  have h₁ := hom_schemeStack_eq_of_iso (X := schemeStack W) (S := S) i
  rw [hβg] at h₁
  refine h₁.trans (strongTrans_eq_of_pt (P := yoneda.obj S) (fun T x => ?_))
  let x' : ULift.{u + 1} (Discrete (T ⟶ W)) := x
  change t.app (op T) (e.app (op T) x'.down.as) ≫ φ = (x'.down.as ≫ s) ≫ φ
  have h' : t.app (op T) (e.app (op T) x'.down.as) = x'.down.as ≫ s :=
    congrArg (fun k => k.app (op T) x'.down.as) h
  rw [h']

/-- The map of scheme stacks determines the map of schemes. -/
theorem eq_of_schemeStackMap_eq {W S : Scheme.{u}} {f g : W ⟶ S}
    (h : schemeStackMap f = schemeStackMap g) : f = g := by
  obtain ⟨k, -, huniq⟩ := schemeStackHom_representation (schemeStackMap f)
  exact (huniq f rfl).trans (huniq g h).symm

/-- The product over `S` of two stacks smooth over `S` is smooth over `S`. -/
theorem isSmoothOver_twoFibreProduct_point {S : Scheme.{u}} {A B : StackOver S}
    (hA : IsSmoothOver A) (hB : IsSmoothOver B) :
    IsSmoothOver (StackOver.twoFibreProduct (B := S) (Y := ⟨schemeStack S, 𝟙 (schemeStack S)⟩)
      (Over.homMk A.toBase (Category.comp_id _))
      (Over.homMk B.toBase (Category.comp_id _))) := by
  obtain ⟨α, hα⟩ := hA
  obtain ⟨β, hβ⟩ := hB
  replace hα : Smooth (A.atlasStr α) := hα
  replace hβ : Smooth (B.atlasStr β) := hβ
  let ρ := A.atlasStr α
  let φ := B.atlasStr β
  obtain ⟨R, e, he⟩ : ∃ (R : SpaceRep (α.map.vcomp A.toBase) (β.map.vcomp B.toBase))
      (e : yoneda.obj (Limits.pullback ρ φ) ≅ R.space),
      yoneda.preimage (e.hom ≫ R.toBase) = Limits.pullback.snd ρ φ := by
    rw [vcomp_eq_schemeStackMap_atlasStr α, vcomp_eq_schemeStackMap_atlasStr β]
    exact spaceRep_schemePullback ρ φ
  have he' : e.hom ≫ R.toBase = yoneda.map (Limits.pullback.snd ρ φ) := by
    rw [← he, yoneda.map_preimage]
  obtain ⟨c, -, e₂, -, hcSm, hcSurj⟩ :=
    twoFibreProduct_atlasComparison_smoothSurj A.toBase B.toBase α.map β.map
      α.isSmooth α.isSurjective β.isSmooth β.isSurjective R
  let V : AlgSpace.{u} := ⟨R.space, R.isAlgebraicSpace⟩
  let e' : yoneda.obj (Limits.pullback ρ φ) ≅ AlgSpace.toPresheaf.obj V := e
  have hSm := isRepresentableWith_vcomp_yonedaIso (V := V) c e' hcSm
  have hSurj := isRepresentableWith_vcomp_yonedaIso (V := V) c e' hcSurj
  let γ : SmoothAtlas (twoFibreProductStack A.toBase B.toBase).toSchPseudofunctor :=
    { U := Limits.pullback ρ φ
      map := _
      isSmooth := hSm
      isSurjective := hSurj }
  obtain ⟨i⟩ := nonempty_comp_square_iso (C := SchPseudofunctor.{u})
    (Pseudofunctor.ofPresheafMap.{u + 1} e'.hom) c
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.toBase B.toBase)
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.toBase B.toBase)
    A.toBase B.toBase (twoFibreProductComm.{u, u + 1} A.toBase B.toBase) _ _ β.map e₂
    (ofPresheafHom R.toBase) R.bicategoricalEquivalenceToBase
  let D : StackOver S :=
    ⟨twoFibreProductStack A.toBase B.toBase, Pseudofunctor.StrongTrans.vcomp
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.toBase B.toBase) A.toBase⟩
  change IsSmoothOver D
  have key : γ.map.vcomp D.toBase = schemeStackMap (Limits.pullback.snd ρ φ ≫ φ) :=
    eq_schemeStackMap_of_square_iso e'.hom R.toBase _ he' β.map B.toBase φ
      (vcomp_eq_schemeStackMap_atlasStr β) _ i
  have hstr : D.atlasStr γ = Limits.pullback.snd ρ φ ≫ φ :=
    eq_of_schemeStackMap_eq ((vcomp_eq_schemeStackMap_atlasStr (B := D) γ).symm.trans key)
  refine ⟨γ, ?_⟩
  change Smooth (D.atlasStr γ)
  rw [hstr]
  have : Smooth ρ := hα
  have : Smooth φ := hβ
  infer_instance

end HodgeAtoms.Stack
