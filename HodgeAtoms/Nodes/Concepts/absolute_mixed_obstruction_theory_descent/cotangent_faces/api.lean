module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_action_realizes_coherent_action
public import HodgeAtoms.Nodes.Concepts.is_absolute_mixed_obstruction_descent
public import HodgeAtoms.Nodes.Concepts.is_presented_cochain_pullback_iso
public import HodgeAtoms.Nodes.Concepts.relative_pot_terms_cartesian
public import HodgeAtoms.Nodes.«def».stack_layer.edidin_graham_relative_mixed_spaces.induced_diagram
public import Mathlib.Analysis.InnerProductSpace.Adjoint

public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marking.api
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.common
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_common_base_smooth

public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.model
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells

public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.cover_models

public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.rank
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.route_point.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.module.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.marking.api
public import HodgeAtoms.Nodes.Concepts.fppf_torsor_cech_translation_laws
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
import all HodgeAtoms.Nodes.Concepts.dm_equivariant_torsor_object_marking
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.stage_cotangent
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.scheme_stack_map_representable_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.relative_theory_base_change_helpers
import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization_laws.linearization_triangle
import HodgeAtoms.Nodes.Concepts.dm_cotangent_action_descent.api
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.cotangent_faces.mixed_cotangent_triangle
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.cotangent_faces.mixed_cotangent_cube
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.cotangent_faces.mixed_cotangent_cech_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste
import HodgeAtoms.Nodes.«def».stack_layer.absolute_edidin_graham_mixed_spaces.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.cover.route.api
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false

set_option cleanup.letToHave false

open CartesianMonoidalCategory MonoidalCategory

/-- A common comparison of face pullbacks allows cancellation of the intermediate isomorphism. -/
theorem mixedCotangentCancel {D R : Type*} [Category* D] [Category* R]
    (F G : D ⥤ R) {A B C : D} {W Y V : R}
    (z : A ≅ C) (x : B ≅ C) (θ : F.obj A ⟶ G.obj A)
    (ca : F.obj B ≅ W) (cb : G.obj B ≅ Y) (α : W ≅ Y)
    (i : F.obj C ⟶ V) (j : G.obj C ⟶ V) [Mono j]
    (hz : F.map z.hom ≫ i = θ ≫ G.map z.hom ≫ j)
    (hx : F.map x.hom ≫ i = (ca ≪≫ α ≪≫ cb.symm).hom ≫ G.map x.hom ≫ j) :
    CommSq (F.map (z ≪≫ x.symm).hom ≫ ca.hom) θ α.hom
      (G.map (z ≪≫ x.symm).hom ≫ cb.hom) := by
  apply (markingSquare_iff_comp_inv _ _ θ ca cb α).mpr
  rw [← cancel_mono (G.map x.hom ≫ j)]
  simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.map_comp, Category.assoc] at *
  rw [← hx, ← F.map_comp_assoc x.inv x.hom, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    Category.id_comp, ← G.map_comp_assoc x.inv x.hom, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    Category.id_comp, hz]

section
universe u
variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {X : StackOver S}
variable {P Z : StackInGroupoids.{u}} (q : StackInGroupoids.Hom P Z)
variable (p : StackInGroupoids.Hom P X.X) (action : DmStackGroupAction (G := G) X.X X.toBase)
variable (O : DmTorsorActionOverlap q p action)
variable (hX : IsDeligneMumford X.X) (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z)
variable (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
variable (hTriple : IsDeligneMumford (tripDom (G := G) X.toBase))

/-- Transport the action isomorphism across the two marked faces of the kernel pair. -/
noncomputable def mixedCotangentActionMap
    {A : DerivedCategory (DifferentialStackModules X.X)}
    (α : EquivariantActionGroupoidDescent S G hX action A hGX
      (smallEtaleHasDerivedCategory _) hTriple (smallEtaleHasDerivedCategory _)) :
  let R := twoFibreProductStack q q
  let hR : IsDeligneMumford R := (dmStackFibreProduct_isDeligneMumford q q hP hZ hP)
  let a : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q q
  let b : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q q
  (dmStackDerivedPullback a hP hR).obj ((dmStackDerivedPullback p hX hP).obj A) ≅
    (dmStackDerivedPullback b hP hR).obj ((dmStackDerivedPullback p hX hP).obj A) :=
  let R := twoFibreProductStack q q
  let hR : IsDeligneMumford R := (dmStackFibreProduct_isDeligneMumford q q hP hZ hP)
  let a : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q q
  let b : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q q
  let product := (groupSchemeActionProduct G X).X
  let s : StackInGroupoids.Hom product X.X := groupSchemeActionProjectionPseudofunctor G X
  let ca := dmDerivedPullbackSquareOfTwoCell (W := R) (U := P) (V := product) (X := X.X)
    p a s O.transition O.before hX hP hGX hR
  let cb := dmDerivedPullbackSquareOfTwoCell (W := R) (U := P) (V := product) (X := X.X)
    p b action.smul O.transition O.afterAction hX hP hGX hR
  ca.app A ≪≫ (dmStackDerivedPullback O.transition hGX hR).mapIso α.descentIso ≪≫ (cb.app A).symm

/-- Compatibility of the two face maps with a common target gives the torsor marking. -/
theorem mixedCotangentMarking
    {E : DerivedCategory (DifferentialStackModules Z)}
    {A : DerivedCategory (DifferentialStackModules X.X)}
    {C : DerivedCategory (DifferentialStackModules P)}
    (z : (dmStackDerivedPullback q hZ hP).obj E ≅ C)
    (x : (dmStackDerivedPullback p hX hP).obj A ≅ C)
    (α : EquivariantActionGroupoidDescent S G hX action A hGX
      (smallEtaleHasDerivedCategory _) hTriple (smallEtaleHasDerivedCategory _)) :
  let R := twoFibreProductStack q q
  let hR : IsDeligneMumford R := (dmStackFibreProduct_isDeligneMumford q q hP hZ hP)
  let a : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q q
  let b : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q q
  let product := (groupSchemeActionProduct G X).X
  let s : StackInGroupoids.Hom product X.X := groupSchemeActionProjectionPseudofunctor G X
  let θ := dmDerivedPullbackSquareOfTwoCell (W := R) (U := P) (V := P) (X := Z)
    q a q b (twoFibreProductComm.{u, u + 1} q q) hZ hP hP hR
  let F := dmStackDerivedPullback a hP hR
  let H := dmStackDerivedPullback b hP hR
  ∀ {V : DerivedCategory (DifferentialStackModules R)} (i : F.obj C ⟶ V) (j : H.obj C ⟶ V),
    IsIso j →
    F.map z.hom ≫ i = θ.hom.app E ≫ H.map z.hom ≫ j →
    F.map x.hom ≫ i = (mixedCotangentActionMap q p action O hX hP hZ hGX hTriple α).hom ≫
      H.map x.hom ≫ j →
    DmEquivariantTorsorObjectMarking q p action O hX hP hZ hGX hTriple (z ≪≫ x.symm) α := by
  intro R hR a b product s θ F H V i j hj hz hx
  let ca := dmDerivedPullbackSquareOfTwoCell (W := R) (U := P) (V := product) (X := X.X)
    p a s O.transition O.before hX hP hGX hR
  let cb := dmDerivedPullbackSquareOfTwoCell (W := R) (U := P) (V := product) (X := X.X)
    p b action.smul O.transition O.afterAction hX hP hGX hR
  letI := hj
  exact mixedCotangentCancel F H z x (θ.hom.app E) (ca.app A) (cb.app A)
    ((dmStackDerivedPullback O.transition hGX hR).mapIso α.descentIso) i j hz hx
end

namespace Stack

/-- The second projection of the kernel pair is the base change along the torsor action. -/
theorem torsorCechSecondCartesian {S : Scheme.{0}} {G E B : Over S}
    [GrpObj G] [ModObj G E] (π : E ⟶ B) [IsFppfGTorsor (G := G) π] {Z : StackInGroupoids.{0}}
    (z : StackInGroupoids.Hom Z (schemeStack B.left)) :
    let P := twoFibreProductStack z (schemeStackMap π.left)
    let p : StackInGroupoids.Hom P Z :=
      TauCeti.Stack.twoFiberProduct.fst.{1,0} z (schemeStackMap π.left)
    let u : StackInGroupoids.Hom P (schemeStack E.left) :=
      TauCeti.Stack.twoFiberProduct.snd.{1,0} z (schemeStackMap π.left)
    let R := twoFibreProductStack p p
    let r₂ : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.snd.{1,0} p p
    let w := fppfTorsorCechTranslation (G := G) π z
    let d := schemeStackMap γ[G,E].left
    ∀ n : (r₂ ≫ u : R.toSchPseudofunctor ⟶ (schemeStack E.left).toSchPseudofunctor) ≅ w ≫ d,
      IsTwoCartesianWithCell u d r₂ w n := by
  intro P p u R r₂ w d n
  refine isTwoCartesianWithCell_iff_points.mpr ⟨?_, ?_, ?_⟩
  · -- Faithful: the second component determines the first over Z by the gluing isos,
    -- and over E by uniqueness of arrows in a discrete fibre.
    intro V x y f g htop _
    have hsnd : f.snd = g.snd := htop
    have hE : f.fst.snd = g.fst.snd := Discrete.hom_eq
    apply Limits.CategoricalPullback.hom_ext _ hsnd
    apply Limits.CategoricalPullback.hom_ext _ hE
    show (p.app V).toFunctor.map f.fst = (p.app V).toFunctor.map g.fst
    apply (cancel_mono y.iso.hom).mp
    rw [f.w, g.w, hsnd]
  · -- Full: conjugate the given second arrow by the gluing isos to get the
    -- first-component arrow over Z; over E use equality of the translations.
    intro V x y a b _
    have ht : ((w.app V).toFunctor.obj x).down.as =
        ((w.app V).toFunctor.obj y).down.as := Discrete.eq_of_hom b
    have hx := fppfTorsorCechTranslationLaws (G := G) π z V x
    have hy := fppfTorsorCechTranslationLaws (G := G) π z V y
    have heqE : x.fst.snd.down.as = y.fst.snd.down.as :=
      hx.2.1.symm.trans ((congrArg (· ≫ (snd G E).left) ht).trans hy.2.1)
    have eArrow : x.fst.snd ⟶ y.fst.snd := Discrete.eqToHom heqE
    let zArrow : (p.app V).toFunctor.obj (x.fst) ⟶ (p.app V).toFunctor.obj (y.fst) :=
      x.iso.hom ≫ a.fst ≫ y.iso.symm.hom
    refine ⟨⟨⟨zArrow, eArrow, ?_⟩, a, ?_⟩, rfl, Discrete.hom_eq⟩
    · exact Discrete.hom_eq
        (X := ((z.app V).toFunctor.obj (x.fst.fst)).down)
        (Y := (((schemeStackMap π.left).app V).toFunctor.obj (y.fst.snd)).down)
    show zArrow ≫ y.iso.hom = x.iso.hom ≫ a.fst
    simp only [zArrow, Category.assoc, Iso.symm_hom, Iso.inv_hom_id, Category.comp_id]
  · -- Essential surjectivity: the first point has the same Z-point, the E-point
    -- `y ≫ snd`, and identity gluing.
    intro V a b θ
    have hθ : a.snd.down.as = b.down.as ≫ γ[G, E].left := Discrete.eq_of_hom θ
    have hact : γ[G, E].left ≫ π.left = (snd G E).left ≫ π.left := by
      have h : γ[G, E] ≫ π = snd G E ≫ π :=
        (inferInstance : IsFppfGTorsor (G := G) π).actOver
      rw [← Over.comp_left, ← Over.comp_left, h]
    have heqB : ((z.app V).toFunctor.obj a.fst).down.as =
        (b.down.as ≫ (snd G E).left) ≫ π.left := by
      have h1 : ((z.app V).toFunctor.obj a.fst).down.as = a.snd.down.as ≫ π.left :=
        Discrete.eq_of_hom a.iso.hom
      rw [h1, hθ]
      simp only [Category.assoc, hact]
    have hobjB : (z.app V).toFunctor.obj a.fst =
        ((schemeStackMap π.left).app V).toFunctor.obj
          (show (schemeStack E.left).toSchPseudofunctor.obj V from
            ⟨⟨b.down.as ≫ (snd G E).left⟩⟩) := by
      apply ULift.ext
      apply Discrete.ext
      exact heqB
    have hβ : b.down.as = ((w.app V).toFunctor.obj
        (show R.toSchPseudofunctor.obj V from
          ⟨⟨a.fst, show (schemeStack E.left).toSchPseudofunctor.obj V from
              ⟨⟨b.down.as ≫ (snd G E).left⟩⟩, eqToIso hobjB⟩, a, Iso.refl _⟩)).down.as := by
      have hx := (fppfTorsorCechTranslationLaws (G := G) π z V
        (show R.toSchPseudofunctor.obj V from
          ⟨⟨a.fst, show (schemeStack E.left).toSchPseudofunctor.obj V from
              ⟨⟨b.down.as ≫ (snd G E).left⟩⟩, eqToIso hobjB⟩, a, Iso.refl _⟩)).2.2
        b.down.as hθ.symm rfl
      exact hx
    refine ⟨⟨⟨a.fst, show (schemeStack E.left).toSchPseudofunctor.obj V from
        ⟨⟨b.down.as ≫ (snd G E).left⟩⟩, eqToIso hobjB⟩, a, Iso.refl _⟩,
      𝟙 a, Discrete.eqToHom hβ.symm, Discrete.hom_eq⟩

end Stack

attribute [local instance] CategoryTheory.uliftCategory

/-- The torsor shear gives two cotangent faces with invertible second comparison. -/
theorem mixedCotangentFaces {k : Type} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) {v : ℤ} :
    let S := Spec (CommRingCat.of k)
    let T := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let M := X.toStackOver
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let hX := X.isDM.1
    let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
    let hGX := groupSchemeActionProduct_isDeligneMumford T M hX
    let hGS := (groupSchemeActionProduct_isDeligneMumford T base (schemeStack_isDeligneMumford S)).isAlgebraicStack
    let q := stackActionQuotientForget T X.stack X.action
      ∀ (a : EdidinGrahamStablePair (K := k) r v X.toStackOver.chowDimension),
    let P := a.principalCover q
    let U := a.pair.torsorObject
    let z := (StackOver.twoFibreProductSnd q a.classifying).left
    let u : StackInGroupoids.Hom P.X (schemeStack U.E.left) :=
      TauCeti.Stack.twoFiberProduct.snd.{1, 0} z (schemeStackMap U.π.left)
    let t := schemeStackMap U.E.hom
    let cover := (a.principalProjection q).left
    let hZ := ((X.comparisons v).mixedDM a).1
    let hU := (schemeStack_isDeligneMumford U.E.left).isAlgebraicStack
    ∀ (hP : IsDeligneMumford P.X) (C : RelativeDmCotangentPresentation u),
    let R := twoFibreProductStack cover cover
    let hR := dmStackFibreProduct_isDeligneMumford cover cover hP hZ hP
    let r₁ : StackInGroupoids.Hom R P.X := TauCeti.Stack.twoFiberProduct.fst.{1, 0} cover cover
    let r₂ : StackInGroupoids.Hom R P.X := TauCeti.Stack.twoFiberProduct.snd.{1, 0} cover cover
    let V := (T.X ⊗ U.E).left
    let w := fppfTorsorCechTranslation (G := T.X) U.π z
    let hV := (schemeStack_isDeligneMumford V).isAlgebraicStack
    let g := schemeStackMap (snd T.X U.E).left
    let d := schemeStackMap γ[T.X, U.E].left
    ∃ (l : (r₁ ≫ u : R.toSchPseudofunctor ⟶ (schemeStack U.E.left).toSchPseudofunctor) ≅ w ≫ g)
      (n : (r₂ ≫ u : R.toSchPseudofunctor ⟶ (schemeStack U.E.left).toSchPseudofunctor) ≅ w ≫ d)
      (Q : RelativeDmCotangentPresentation w),
      IsIso (RelativeDmCotangentDescent hP hR hU hV u w r₂ d n C Q).val := by
  intro S T M base hX hS hGX hGS q a P U z u t cover hZ hU hP C R hR r₁ r₂ V w hV g d
  have hl : r₁.vcomp u = w.vcomp g := by
    apply strongTrans_eq_of_pt (P := yoneda.obj U.E.left)
    intro W x
    exact (fppfTorsorCechTranslationLaws (G := T.X) U.π z ⟨Opposite.op W⟩ x).2.1.symm
  have hn : r₂.vcomp u = w.vcomp d := by
    apply strongTrans_eq_of_pt (P := yoneda.obj U.E.left)
    intro W x
    exact (fppfTorsorCechTranslationLaws (G := T.X) U.π z ⟨Opposite.op W⟩ x).1.symm
  let Q := RelativeDmCotangentPresentation.ofSmoothAtlas (f := w) hR hV hV.nonempty_smoothAtlas.some
  refine ⟨eqToIso hl, eqToIso hn, Q, ?_⟩
  have hπ : Flat U.π.left := U.isTorsor.isFlat
  have hσ : IsIso (fppfTorsorMap U.π U.isTorsor.actOver) := U.isTorsor.isTorsorIso
  have hd : Flat γ[T.X,U.E].left := by
    rw [← fppfTorsorMap_fst U.π U.isTorsor.actOver]
    infer_instance
  exact cotangentDescent_isIso_of_flatCell hP hR hU hV
    (schemeStackMap_representableFlat γ[T.X,U.E].left)
    (torsorCechSecondCartesian (G := T.X) U.π z (eqToIso hn)) C Q

/-- The two paths from the stage cotangent complex agree on the torsor overlap. -/
theorem mixedCotangentCech {k : Type} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) {v : ℤ} :
    let S := Spec (CommRingCat.of k)
    let T := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let M := X.toStackOver
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let hX := X.isDM.1
    let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
    let hGX := groupSchemeActionProduct_isDeligneMumford T M hX
    let hGS := (groupSchemeActionProduct_isDeligneMumford T base (schemeStack_isDeligneMumford S)).isAlgebraicStack
    let q := stackActionQuotientForget T X.stack X.action
    let D := absoluteEdidinGrahamMixedSpaces q
      ∀ (a : EdidinGrahamStablePair (K := k) r v X.toStackOver.chowDimension)
        (f : StackInGroupoids.Hom (a.mixed q).X (a.mixed D.baseAction).X)
        (hB : IsAlgebraicStack (a.mixed D.baseAction).X),
    let P := a.principalCover q
    let U := a.pair.torsorObject
    let z := (StackOver.twoFibreProductSnd q a.classifying).left
    let u : StackInGroupoids.Hom P.X (schemeStack U.E.left) :=
      TauCeti.Stack.twoFiberProduct.snd.{1, 0} z (schemeStackMap U.π.left)
    let t := schemeStackMap U.E.hom
    let cover := (a.principalProjection q).left
    let hZ := ((X.comparisons v).mixedDM a).1
    let hU := (schemeStack_isDeligneMumford U.E.left).isAlgebraicStack
    ∀ (hP : IsDeligneMumford P.X)
      (A : RelativeDmCotangentPresentation f)
      (b : StackInGroupoids.Hom (schemeStack U.E.left) (a.mixed D.baseAction).X)
      (_ : Nonempty ((b ≫ (StackOver.twoFibreProductSnd D.baseAction a.classifying).left :
        (schemeStack U.E.left).toSchPseudofunctor ⟶ (schemeStack a.pair.quotient.left).toSchPseudofunctor) ≅
          schemeStackMap U.π.left))
      (cell : (cover ≫ f : P.X.toSchPseudofunctor ⟶ (a.mixed D.baseAction).X.toSchPseudofunctor) ≅ u ≫ b)
      (C : RelativeDmCotangentPresentation u),
      f = ((D.inducedDiagram v X.toStackOver.chowDimension).stage a).left →
      IsTwoCartesianWithCell f b cover u cell →
    let R := twoFibreProductStack cover cover
    let hR := dmStackFibreProduct_isDeligneMumford cover cover hP hZ hP
    let r₁ : StackInGroupoids.Hom R P.X := TauCeti.Stack.twoFiberProduct.fst.{1, 0} cover cover
    let r₂ : StackInGroupoids.Hom R P.X := TauCeti.Stack.twoFiberProduct.snd.{1, 0} cover cover
    let V := (T.X ⊗ U.E).left
    let w := fppfTorsorCechTranslation (G := T.X) U.π z
    let hV := (schemeStack_isDeligneMumford V).isAlgebraicStack
    let g := schemeStackMap (snd T.X U.E).left
    let d := schemeStackMap γ[T.X, U.E].left
    ∀ (l : (r₁ ≫ u : R.toSchPseudofunctor ⟶ (schemeStack U.E.left).toSchPseudofunctor) ≅ w ≫ g)
      (n : (r₂ ≫ u : R.toSchPseudofunctor ⟶ (schemeStack U.E.left).toSchPseudofunctor) ≅ w ≫ d)
      (Q : RelativeDmCotangentPresentation w),
    let i := (RelativeDmCotangentDescent hP hR hU hV u w r₁ g l C Q).val
    let j := (RelativeDmCotangentDescent hP hR hU hV u w r₂ d n C Q).val
    let F := dmStackDerivedPullback r₁ hP hR
    let G := dmStackDerivedPullback r₂ hP hR
    let Zcot := (RelativeDmCotangentDescent hZ hP hB hU f u cover b cell A C).val
    let θ := dmDerivedPullbackSquareOfTwoCell cover r₁ cover r₂
      (twoFibreProductComm.{0, 1} cover cover) hZ hP hP hR
    F.map Zcot ≫ i = θ.hom.app (A.cotangentObject hZ hB) ≫ G.map Zcot ≫ j := by
  intro S T M base hX hS hGX hGS q D a f hB P U z u t cover hZ hU hP A b hb cell C hf hz
    R hR r₁ r₂ V w hV g d l n Q
  obtain ⟨hb⟩ := hb
  let BT := quotientStackOver (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))))
    (Over.mk (𝟙 (Spec (CommRingCat.of k))))
  have aux : ∀ (B : StackOver (Spec (CommRingCat.of k))) (s : StackOver.Hom B BT),
      B = BT → HEq s (𝟙 (StackOver.toOver BT)) →
      (StackOver.twoFibreProductSnd s a.classifying).left.IsFiberwiseEquiv := by
    intro B s h hs
    subst B
    cases eq_of_heq hs
    exact StackInGroupoids.twoFiberProduct.isFiberwiseEquiv_snd_id (Z := BT.X)
      (g := a.classifying.left)
  have he := aux D.base D.baseAction (absoluteEdidinGrahamMixedSpaces_base (q := q))
    (absoluteEdidinGrahamMixedSpaces_baseAction_heq (q := q))
  have hact : γ[T.X, U.E].left ≫ U.π.left = (snd T.X U.E).left ≫ U.π.left := by
    have h := congrArg (fun φ => φ.left) U.isTorsor.actOver
    rwa [Over.comp_left, Over.comp_left] at h
  have hproj : (g ≫ schemeStackMap U.π.left :
        (schemeStack V).toSchPseudofunctor ⟶ (schemeStack a.pair.quotient.left).toSchPseudofunctor) =
      (d ≫ schemeStackMap U.π.left :
        (schemeStack V).toSchPseudofunctor ⟶ (schemeStack a.pair.quotient.left).toSchPseudofunctor) := by
    show g.vcomp (schemeStackMap U.π.left) = d.vcomp (schemeStackMap U.π.left)
    have e1 : g.vcomp (schemeStackMap U.π.left) =
        schemeStackMap ((snd T.X U.E).left ≫ U.π.left) :=
      (schemeStackMap_comp_eq _ _).symm
    have e2 : d.vcomp (schemeStackMap U.π.left) =
        schemeStackMap (γ[T.X, U.E].left ≫ U.π.left) :=
      (schemeStackMap_comp_eq _ _).symm
    rw [e1, e2, hact]
  let gm : (schemeStack V).toSchPseudofunctor ⟶
      (schemeStack U.E.left).toSchPseudofunctor := g
  let dm : (schemeStack V).toSchPseudofunctor ⟶
      (schemeStack U.E.left).toSchPseudofunctor := d
  let bb : (schemeStack U.E.left).toSchPseudofunctor ⟶
      (a.mixed D.baseAction).X.toSchPseudofunctor := b
  let ss : (a.mixed D.baseAction).X.toSchPseudofunctor ⟶
      (schemeStack a.pair.quotient.left).toSchPseudofunctor :=
    (StackOver.twoFibreProductSnd D.baseAction a.classifying).left
  let πq : (schemeStack U.E.left).toSchPseudofunctor ⟶
      (schemeStack a.pair.quotient.left).toSchPseudofunctor := schemeStackMap U.π.left
  have he' : StackInGroupoids.Hom.IsFiberwiseEquiv ss := he
  have hb' : bb ≫ ss ≅ πq := hb
  have hproj' : gm ≫ πq = dm ≫ πq := hproj
  obtain ⟨β⟩ := exists_iso_comp_of_comp_eq_of_isFiberwiseEquiv ss he' hb' hproj'
  have hθ := twoCell_pasting_eq_of_isFiberwiseEquiv (p₁ := r₁) (p₂ := r₂) (cover := cover)
    (f := f) (u := u) (b := b) (w := w) (g := g) (d := d) ss he'
    (twoFibreProductComm.{0, 1} cover cover) β cell l n
  have paste := relativeDmCotangentDescent_comp_eq_comp hZ hP hP hR hB hU hU hV
    (f := f) (f₁ := u) (f₂ := u) (f₃ := w)
    (g₁ := cover) (h₁ := b) (k₁ := r₁) (l₁ := g)
    (g₂ := cover) (h₂ := b) (k₂ := r₂) (l₂ := d)
    (e₁ := cell) (e₁' := l) (e₂ := cell) (e₂' := n)
    (twoFibreProductComm.{0, 1} cover cover) β hθ A C C Q
  show (dmStackDerivedPullback r₁ hP hR).map
        (RelativeDmCotangentDescent hZ hP hB hU f u cover b cell A C).val ≫
      (RelativeDmCotangentDescent hP hR hU hV u w r₁ g l C Q).val =
    (dmDerivedPullbackSquareOfTwoCell cover r₁ cover r₂
        (twoFibreProductComm.{0, 1} cover cover) hZ hP hP hR).hom.app
        (A.cotangentObject hZ hB) ≫
      (dmStackDerivedPullback r₂ hP hR).map
        (RelativeDmCotangentDescent hZ hP hB hU f u cover b cell A C).val ≫
      (RelativeDmCotangentDescent hP hR hU hV u w r₂ d n C Q).val
  have hcomp : (dmDerivedPullbackCompIso cover r₁ hZ hP hR).hom.app
        (A.cotangentObject hZ hB) ≫
      (dmDerivedPullbackSquareOfTwoCell cover r₁ cover r₂
          (twoFibreProductComm.{0, 1} cover cover) hZ hP hP hR).hom.app
          (A.cotangentObject hZ hB) =
      (dmEtaleDerivedTwoMorphism hZ hR (twoFibreProductComm.{0, 1} cover cover)).hom.app
        (A.cotangentObject hZ hB) ≫
      (dmDerivedPullbackCompIso cover r₂ hZ hP hR).hom.app (A.cotangentObject hZ hB) := by
    simp only [dmDerivedPullbackSquareOfTwoCell, Iso.trans_hom, Iso.symm_hom,
      NatTrans.comp_app]
    simp only [← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]
  apply (cancel_epi ((dmDerivedPullbackCompIso cover r₁ hZ hP hR).hom.app
    (A.cotangentObject hZ hB))).mp
  simp only [← Category.assoc, hcomp]
  simp only [Category.assoc]
  exact paste

set_option quotPrecheck false in
local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z

/-- A product comparison over the shear identifies both cotangent routes by the two base-change cubes. -/
theorem mixedCotangentActionOfProduct {S U V : Scheme.{0}} {T : Over S} [GrpObj T] [Flat T.hom]
    {M : StackOver S} {P Z : StackInGroupoids.{0}}
    (cover : StackInGroupoids.Hom P Z) (p : StackInGroupoids.Hom P M.X)
    (act : DmStackGroupAction (G := T) M.X M.toBase)
    (O : DmTorsorActionOverlap cover p act)
    (hX : IsDeligneMumford M.X) (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z)
    (hGX : IsDeligneMumford (groupSchemeActionProduct T M).X)
    (hTriple : IsDeligneMumford (tripDom (G := T) M.toBase))
    (u : StackInGroupoids.Hom P (schemeStack U))
    (t : StackInGroupoids.Hom (schemeStack U) (schemeStack S))
    (e : (p ≫ M.toBase : St P ⟶ St (schemeStack S)) ≅ u ≫ t) :
    let base : StackOver S := ⟨schemeStack S, 𝟙 (St (schemeStack S))⟩
    let R := twoFibreProductStack cover cover
    let r₁ : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.fst.{1,0} cover cover
    let r₂ : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.snd.{1,0} cover cover
    ∀ (actS : DmStackGroupAction (G := T) base.X base.toBase)
      (m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS)
      (w : StackInGroupoids.Hom R (schemeStack V))
      (g d : StackInGroupoids.Hom (schemeStack V) (schemeStack U))
      (l : (r₁ ≫ u : St R ⟶ St (schemeStack U)) ≅ w ≫ g)
      (n : (r₂ ≫ u : St R ⟶ St (schemeStack U)) ≅ w ≫ d)
      (b : StackInGroupoids.Hom (schemeStack V) (groupSchemeActionProduct T base).X)
      (eb : (O.transition ≫ m.onProduct : St R ⟶ St (groupSchemeActionProduct T base).X) ≅ w ≫ b)
      (eg : (g ≫ t : St (schemeStack V) ⟶ St (schemeStack S)) ≅ b ≫ groupSchemeActionProjectionPseudofunctor T base)
      (ed : (d ≫ t : St (schemeStack V) ⟶ St (schemeStack S)) ≅ b ≫ actS.smul)
      (hS : IsAlgebraicStack base.X) (hGS : IsAlgebraicStack (groupSchemeActionProduct T base).X)
      (hU : IsAlgebraicStack (schemeStack U)) (hV : IsAlgebraicStack (schemeStack V))
      (A : RelativeDmCotangentPresentation M.toBase) (B : RelativeDmCotangentPresentation m.onProduct)
      (C : RelativeDmCotangentPresentation u) (Q : RelativeDmCotangentPresentation w),
    let hR := dmStackFibreProduct_isDeligneMumford cover cover hP hZ hP
    let i := (RelativeDmCotangentDescent hP hR hU hV u w r₁ g l C Q).val
    let j := (RelativeDmCotangentDescent hP hR hU hV u w r₂ d n C Q).val
    let F := dmStackDerivedPullback r₁ hP hR
    let G := dmStackDerivedPullback r₂ hP hR
    let Xcot := (RelativeDmCotangentDescent hX hP hS hU M.toBase u p t e A C).val
    let α := mixedCotangentActionMap cover p act O hX hP hZ hGX hTriple
      (dmCotangentActionDescent m hX hS hGX hGS A B (inferInstance : Flat T.hom) hTriple)
    F.map Xcot ≫ i = α.hom ≫ G.map Xcot ≫ j := by
  intro base R r₁ r₂ actS m w g d l n b eb eg ed hS hGS hU hV A B C Q hR i j F G Xcot α
  exact mixedCotangentCubePair (M₁ := M.X) (M₂ := (groupSchemeActionProduct T M).X)
    (B₁ := base.X) (B₂ := (groupSchemeActionProduct T base).X)
    (C₁ := schemeStack U) (C₂ := schemeStack V) (U₁ := P) (U₂ := R)
    hX hGX hP hR hS hGS hU hV
    M.toBase m.onProduct t b p u O.transition w e eb
    (groupSchemeActionProjectionPseudofunctor T M) (groupSchemeActionProjectionPseudofunctor T base)
    g r₁ (eqToIso m.onProduct_snd.symm) eg O.before l
    act.smul actS.smul d r₂ (eqToIso m.smul_hom) ed O.afterAction n
    (fun W {a b} f g => Discrete.hom_eq (X := a.down) (Y := b.down))
    A B C Q
    (dmCotangentTorusLinearization m hX hS hGX hGS A B (inferInstance : Flat T.hom))
    (dmCotangentActionDescent m hX hS hGX hGS A B (inferInstance : Flat T.hom) hTriple).descentIso
    (dmCotangentTorusLinearization_hom_comp m hX hS hGX hGS A B (inferInstance : Flat T.hom))
    (dmCotangentActionDescent_descentIso m hX hS hGX hGS A B (inferInstance : Flat T.hom) hTriple)

/-- The translation to the action product lies over the projection from the torsor shear to the group. -/
theorem mixedCotangentProductCell {k : Type} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) {v : ℤ} :
    let S := Spec (CommRingCat.of k)
    let T := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let M := X.toStackOver
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let q := stackActionQuotientForget T X.stack X.action
    ∀ (act : DmStackGroupAction (G := T.X) M.X M.toBase)
      (actS : DmStackGroupAction (G := T.X) base.X base.toBase)
      (_ : actS.smul = groupSchemeActionProjectionPseudofunctor T.X base)
      (m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS),
      ∀ (a : EdidinGrahamStablePair (K := k) r v X.toStackOver.chowDimension),
    let P := a.principalCover q
    let U := a.pair.torsorObject
    let z := (StackOver.twoFibreProductSnd q a.classifying).left
    let u : StackInGroupoids.Hom P.X (schemeStack U.E.left) :=
      TauCeti.Stack.twoFiberProduct.snd.{1, 0} z (schemeStackMap U.π.left)
    let t := schemeStackMap U.E.hom
    let cover := (a.principalProjection q).left
    ∀ (p : StackInGroupoids.Hom P.X M.X)
      (e : (p ≫ M.toBase : P.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅ u ≫ t)
      (afterAction : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (StackInGroupoids.twoFiberProduct cover cover).toSchPseudofunctor)
          (G := M.X.toSchPseudofunctor))
        ((TauCeti.Stack.twoFiberProduct.snd.{1, 0} cover cover).vcomp p)
        ((a.cechActionTransition q M p e).val.vcomp act.smul)),
      let O := a.markedActionOverlap q M act p e afterAction
    let R := twoFibreProductStack cover cover
    let V := (T.X ⊗ U.E).left
    let w := fppfTorsorCechTranslation (G := T.X) U.π z
    let g := schemeStackMap (snd T.X U.E).left
    let d := schemeStackMap γ[T.X, U.E].left
    ∃ b : StackInGroupoids.Hom (schemeStack V) (groupSchemeActionProduct T.X base).X,
      Nonempty ((O.transition ≫ m.onProduct : St R ⟶ St (groupSchemeActionProduct T.X base).X) ≅ w ≫ b) ∧
      Nonempty ((g ≫ t : St (schemeStack V) ⟶ St (schemeStack S)) ≅ b ≫ groupSchemeActionProjectionPseudofunctor T.X base) ∧
      Nonempty ((d ≫ t : St (schemeStack V) ⟶ St (schemeStack S)) ≅ b ≫ actS.smul) := by
  intro S T M base q act actS hs m a P U z u t cover p e afterAction O R V w g d
  have hagree : (schemeStackMap (fst T.X U.E).left).vcomp (schemeOverStack T.X).toBase =
      (g.vcomp t).vcomp base.toBase := by
    apply strongTrans_eq_of_pt (P := yoneda.obj S)
    intro W x
    change (x.down.as ≫ (fst T.X U.E).left) ≫ T.X.hom =
      (x.down.as ≫ (snd T.X U.E).left) ≫ U.E.hom
    rw [Category.assoc, Category.assoc, Over.w (fst T.X U.E), Over.w (snd T.X U.E)]
  let b : StackInGroupoids.Hom (schemeStack V) (groupSchemeActionProduct T.X base).X :=
    schemeStackPullbackPair (schemeStackMap (fst T.X U.E).left) (g.vcomp t) hagree
  have hbfst : b.vcomp (actFst (G := T.X) base.toBase) =
      schemeStackMap (fst T.X U.E).left :=
    schemeStackPullbackPair_fst _ _ _
  have hbsnd : b.vcomp (groupSchemeActionProjectionPseudofunctor T.X base) = g.vcomp t :=
    schemeStackPullbackPair_snd _ _ _
  have hcech : a.cechGroupTransition q =
      w.vcomp (schemeStackMap (fst T.X U.E).left) := rfl
  have hdt : d.vcomp t = g.vcomp t := by
    have hact : γ[T.X, U.E].left ≫ U.π.left = (snd T.X U.E).left ≫ U.π.left := by
      have h := congrArg (fun φ => φ.left) U.isTorsor.actOver
      rwa [Over.comp_left, Over.comp_left] at h
    have hγ : γ[T.X, U.E].left ≫ U.E.hom = (snd T.X U.E).left ≫ U.E.hom := by
      rw [← Over.w U.π, ← Category.assoc, ← Category.assoc, hact]
    apply strongTrans_eq_of_pt (P := yoneda.obj S)
    intro W x
    change (x.down.as ≫ γ[T.X, U.E].left) ≫ U.E.hom =
      (x.down.as ≫ (snd T.X U.E).left) ≫ U.E.hom
    rw [Category.assoc, Category.assoc, hγ]
  have hed : d.vcomp t = b.vcomp actS.smul := by
    rw [hdt, ← hbsnd, hs]
  refine ⟨b, ?_, ⟨eqToIso hbsnd.symm⟩, ⟨eqToIso hed⟩⟩
  have hOeq : O.transition = (a.markedActionOverlap q M act p e afterAction).transition := rfl
  have hfst : O.transition.vcomp (m.onProduct.vcomp (actFst (G := T.X) base.toBase)) =
      w.vcomp (b.vcomp (actFst (G := T.X) base.toBase)) := by
    rw [m.onProduct_fst, hOeq, markedActionOverlap_fst, hcech, hbfst]
  have hcomp : (O.transition.vcomp m.onProduct).vcomp (actFst (G := T.X) base.toBase) =
      (w.vcomp b).vcomp (actFst (G := T.X) base.toBase) := by
    rw [strongTrans_vcomp_assoc, strongTrans_vcomp_assoc, hfst]
  have hsfst : (actFst (G := T.X) base.toBase).IsFiberwiseEquiv :=
    StackInGroupoids.twoFiberProduct.isFiberwiseEquiv_fst (groupToBase (G := T.X)) base.toBase
      (StackInGroupoids.Hom.isFiberwiseEquiv_id (schemeStack S))
  exact exists_iso_of_iso_comp_isFiberwiseEquiv_schemeStack (actFst (G := T.X) base.toBase)
    hsfst (eqToIso hcomp)

/-- On the torsor overlap the action comparison intertwines the two cotangent faces. -/
theorem mixedCotangentAction {k : Type} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) {v : ℤ} :
    let S := Spec (CommRingCat.of k)
    let T := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let M := X.toStackOver
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let hX := X.isDM.1
    let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
    let hGX := groupSchemeActionProduct_isDeligneMumford T M hX
    let hGS := (groupSchemeActionProduct_isDeligneMumford T base (schemeStack_isDeligneMumford S)).isAlgebraicStack
    let q := stackActionQuotientForget T X.stack X.action
    let D := absoluteEdidinGrahamMixedSpaces q
    ∀ (act : DmStackGroupAction (G := T.X) M.X M.toBase)
      (_ : DmActionRealizesCoherentAction (X := X.stack) act X.action)
      (actS : DmStackGroupAction (G := T.X) base.X base.toBase)
      (_ : actS.smul = groupSchemeActionProjectionPseudofunctor T.X base)
      (m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS)
      (E : EquivariantPerfectObstructionTheory (X := M) (Y := base) m hX hS hGX hGS (inferInstance : Flat T.X.hom)),
      ∀ (a : EdidinGrahamStablePair (K := k) r v X.toStackOver.chowDimension),
    let P := a.principalCover q
    let U := a.pair.torsorObject
    let z := (StackOver.twoFibreProductSnd q a.classifying).left
    let u : StackInGroupoids.Hom P.X (schemeStack U.E.left) :=
      TauCeti.Stack.twoFiberProduct.snd.{1, 0} z (schemeStackMap U.π.left)
    let t := schemeStackMap U.E.hom
    let cover := (a.principalProjection q).left
    let hZ := ((X.comparisons v).mixedDM a).1
    let hU := (schemeStack_isDeligneMumford U.E.left).isAlgebraicStack
    ∀ (hP : IsDeligneMumford P.X)
      (p : StackInGroupoids.Hom P.X M.X)
      (e : (p ≫ M.toBase : P.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅ u ≫ t)
      (afterAction : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (StackInGroupoids.twoFiberProduct cover cover).toSchPseudofunctor)
          (G := M.X.toSchPseudofunctor))
        ((TauCeti.Stack.twoFiberProduct.snd.{1, 0} cover cover).vcomp p)
        ((a.cechActionTransition q M p e).val.vcomp act.smul))
      (C : RelativeDmCotangentPresentation u),
      IsTwoCartesianWithCell M.toBase t p u e →
      let O := a.markedActionOverlap q M act p e afterAction
    let R := twoFibreProductStack cover cover
    let hR := dmStackFibreProduct_isDeligneMumford cover cover hP hZ hP
    let r₁ : StackInGroupoids.Hom R P.X := TauCeti.Stack.twoFiberProduct.fst.{1, 0} cover cover
    let r₂ : StackInGroupoids.Hom R P.X := TauCeti.Stack.twoFiberProduct.snd.{1, 0} cover cover
    let V := (T.X ⊗ U.E).left
    let w := fppfTorsorCechTranslation (G := T.X) U.π z
    let hV := (schemeStack_isDeligneMumford V).isAlgebraicStack
    let g := schemeStackMap (snd T.X U.E).left
    let d := schemeStackMap γ[T.X, U.E].left
    ∀ (l : (r₁ ≫ u : R.toSchPseudofunctor ⟶ (schemeStack U.E.left).toSchPseudofunctor) ≅ w ≫ g)
      (n : (r₂ ≫ u : R.toSchPseudofunctor ⟶ (schemeStack U.E.left).toSchPseudofunctor) ≅ w ≫ d)
      (Q : RelativeDmCotangentPresentation w),
    let i := (RelativeDmCotangentDescent hP hR hU hV u w r₁ g l C Q).val
    let j := (RelativeDmCotangentDescent hP hR hU hV u w r₂ d n C Q).val
    let F := dmStackDerivedPullback r₁ hP hR
    let G := dmStackDerivedPullback r₂ hP hR
    IsIso j → ∀ B : RelativeDmCotangentPresentation m.onProduct,
    let Xcot := (RelativeDmCotangentDescent hX hP hS hU M.toBase u p t e E.underlying.presentation C).val
    let α := mixedCotangentActionMap cover p act O hX hP hZ hGX E.linearization.hTriple
      (dmCotangentActionDescent m hX hS hGX hGS E.underlying.presentation B
        (inferInstance : Flat T.X.hom) E.linearization.hTriple)
    F.map Xcot ≫ i = α.hom ≫ G.map Xcot ≫ j := by
  intro S T M base hX hS hGX hGS q D act ha actS hs m E a P U z u t cover hZ hU
    hP p e after C hx O R hR r₁ r₂ V w hV g d l n Q i j F G hj B Xcot α
  obtain ⟨b, ⟨eb⟩, ⟨eg⟩, ⟨ed⟩⟩ := mixedCotangentProductCell X act actS hs m a p e after
  exact mixedCotangentActionOfProduct cover p act O hX hP hZ hGX E.linearization.hTriple u t e
    actS m w g d l n b eb eg ed hS hGS hU hV E.underlying.presentation B C Q

/-- The cotangent base changes respect the marked transition on
the kernel pair of the principal cover. -/
theorem absoluteMixedMarkedCotangent {k : Type} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) {v : ℤ} :
    let S := Spec (CommRingCat.of k)
    let T := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let M := X.toStackOver
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let hX := X.isDM.1
    let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
    let hGX := groupSchemeActionProduct_isDeligneMumford T M hX
    let hGS := (groupSchemeActionProduct_isDeligneMumford T base (schemeStack_isDeligneMumford S)).isAlgebraicStack
    let q := stackActionQuotientForget T X.stack X.action
    let D := absoluteEdidinGrahamMixedSpaces q
    ∀ (act : DmStackGroupAction (G := T.X) M.X M.toBase)
      (_ : DmActionRealizesCoherentAction (X := X.stack) act X.action)
      (actS : DmStackGroupAction (G := T.X) base.X base.toBase)
      (_ : actS.smul = groupSchemeActionProjectionPseudofunctor T.X base)
      (m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS)
      (E : EquivariantPerfectObstructionTheory (X := M) (Y := base) m hX hS hGX hGS (inferInstance : Flat T.X.hom)),
      ∀ (a : EdidinGrahamStablePair (K := k) r v X.toStackOver.chowDimension)
        (f : StackInGroupoids.Hom (a.mixed q).X (a.mixed D.baseAction).X)
        (hB : IsAlgebraicStack (a.mixed D.baseAction).X),
    let P := a.principalCover q
    let U := a.pair.torsorObject
    let z := (StackOver.twoFibreProductSnd q a.classifying).left
    let u : StackInGroupoids.Hom P.X (schemeStack U.E.left) :=
      TauCeti.Stack.twoFiberProduct.snd.{1, 0} z (schemeStackMap U.π.left)
    let t := schemeStackMap U.E.hom
    let cover := (a.principalProjection q).left
    let hZ := ((X.comparisons v).mixedDM a).1
    let hU := (schemeStack_isDeligneMumford U.E.left).isAlgebraicStack
    ∀ (hP : IsDeligneMumford P.X)
      (A : RelativeDmCotangentPresentation f)
      (p : StackInGroupoids.Hom P.X M.X)
      (e : (p ≫ M.toBase : P.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅ u ≫ t)
      (b : StackInGroupoids.Hom (schemeStack U.E.left) (a.mixed D.baseAction).X)
      (_ : Nonempty ((b ≫ (StackOver.twoFibreProductSnd D.baseAction a.classifying).left :
        (schemeStack U.E.left).toSchPseudofunctor ⟶ (schemeStack a.pair.quotient.left).toSchPseudofunctor) ≅
          schemeStackMap U.π.left))
      (cell : (cover ≫ f : P.X.toSchPseudofunctor ⟶ (a.mixed D.baseAction).X.toSchPseudofunctor) ≅ u ≫ b)
      (sqAtlas : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := P.X.toSchPseudofunctor)
          (G := (stackActionQuotient T X.stack X.action).X.toSchPseudofunctor))
        (cover.vcomp (a.toQuotient q).left)
        (p.vcomp (stackActionQuotientAtlasMap T X.stack X.action).left))
      (afterAction : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (StackInGroupoids.twoFiberProduct cover cover).toSchPseudofunctor)
          (G := M.X.toSchPseudofunctor))
        ((TauCeti.Stack.twoFiberProduct.snd.{1, 0} cover cover).vcomp p)
        ((a.cechActionTransition q M p e).val.vcomp act.smul))
      (actAtlasCell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (groupSchemeActionProduct T.X M).X.toSchPseudofunctor)
          (G := (stackActionQuotient T X.stack X.action).X.toSchPseudofunctor))
        (act.smul.vcomp (stackActionQuotientAtlasMap T X.stack X.action).left)
        ((groupSchemeActionProjectionPseudofunctor T.X M).vcomp
          (stackActionQuotientAtlasMap T X.stack X.action).left))
      (C : RelativeDmCotangentPresentation u),
      f = ((D.inducedDiagram v X.toStackOver.chowDimension).stage a).left →
      IsTwoCartesianWithCell (a.toQuotient q).left
          (stackActionQuotientAtlasMap T X.stack X.action).left cover p sqAtlas →
      a.atlasRouteEquality X act p e sqAtlas afterAction actAtlasCell →
      ActionAtlasMultiplicative (X := M) act
          (stackActionQuotientAtlasMap T X.stack X.action).left actAtlasCell →
      IsTwoCartesianWithCell f b cover u cell →
      IsTwoCartesianWithCell M.toBase t p u e →
      let O := a.markedActionOverlap q M act p e afterAction
      let Zcot := (RelativeDmCotangentDescent hZ hP hB hU f u cover b cell
        A C).val
      let Xcot := (RelativeDmCotangentDescent hX hP hS hU M.toBase u p t e E.underlying.presentation C).val
      ∀ (iZ : IsIso Zcot) (iX : IsIso Xcot) (B : RelativeDmCotangentPresentation m.onProduct),
      DmEquivariantTorsorObjectMarking cover p act O hX hP hZ hGX E.linearization.hTriple
        (@asIso _ _ _ _ Zcot iZ ≪≫ (@asIso _ _ _ _ Xcot iX).symm)
        (dmCotangentActionDescent m hX hS hGX hGS E.underlying.presentation B
          (inferInstance : Flat T.X.hom) E.linearization.hTriple) := by
  intro S T M base hX hS hGX hGS q D act ha actS hs m E a f hB P U z u t cover hZ hU
    hP A p e b hb cell sq after ac C hf _ _ _ hz hx O Zcot Xcot iZ iX B
  obtain ⟨l, n, Q, hj⟩ := mixedCotangentFaces X a hP C
  have ez := mixedCotangentCech X a f hB hP A b hb cell C hf hz l n Q
  have ex := mixedCotangentAction X act ha actS hs m E a hP p e after C hx l n Q hj B
  exact mixedCotangentMarking cover p act O hX hP hZ hGX E.linearization.hTriple
    (@asIso _ _ _ _ Zcot iZ) (@asIso _ _ _ _ Xcot iX)
    (dmCotangentActionDescent m hX hS hGX hGS E.underlying.presentation B
      (inferInstance : Flat T.X.hom) E.linearization.hTriple) _ _ hj ez ex

end HodgeAtoms
