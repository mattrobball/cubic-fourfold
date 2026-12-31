module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.frames
public import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedPushforward.BaseChangePastingOnRingedTopoi
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.reindex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.reindex.core
import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange.api
import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange.paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_pushforward_composition_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pullSingleComp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pullSingleIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_flat_base_change_comparison.mate_components
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.schemeDerivedPullbackId
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.singleToPushforwardRestrict

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules (pullback derivedPushforwardBaseChange
  derivedPushforwardCompIso derivedAdjunction)
open Stacks.Cohomology.DerivedBaseChangePasting

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
local notation "D[" X ", " n "]" => DerivedCategory.singleFunctor (Scheme.Modules X) n
set_option quotPrecheck false in
local notation "L[" f "]" =>
  @Functor.totalLeftDerived _ _ _ _ _ _
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    _
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose

set_option quotPrecheck false in

/-- The mate formula for the base-change map evaluated at the counit of an adjunction. -/
theorem directImageBaseChange_counit_eq {C P Y X : Scheme.{u}}
    (i : C ⟶ P) (i' : Y ⟶ X) (a : X ⟶ P) (k : Y ⟶ C)
    (h : CommSq k i' i a) (M : DerivedCategory C.Modules) :
    L[i'].map ((Scheme.Modules.derivedPushforwardBaseChange i i' a k h).app M) ≫
        (derivedAdjunction i').counit.app (L[k].obj M) =
      (Scheme.Modules.derivedPullbackSquareIso i i' a k h).hom.app (R[i].obj M) ≫
        L[k].map ((derivedAdjunction i).counit.app M) := by
  rw [Scheme.Modules.derivedPushforwardBaseChange_eq_mate]
  exact HodgeAtoms.map_mateEquiv_app_counit (derivedAdjunction i) (derivedAdjunction i')
    (Scheme.Modules.derivedPullbackSquareIso i i' a k h).hom M

/-- The inverse composition isomorphism of derived direct images followed by the counit is the
inverse pullback composition isomorphism followed by the two counits. -/
theorem derivedPushforwardCompIso_inv_counit_app {X : Scheme.{u}} {B B' : Type u}
    [CommRing B] [CommRing B']
    (w : Spec (CommRingCat.of B') ⟶ Spec (CommRingCat.of B))
    (j : Spec (CommRingCat.of B) ⟶ X)
    (N : DerivedCategory (Spec (CommRingCat.of B')).Modules) :
    L[w ≫ j].map
        ((Scheme.Modules.derivedPushforwardCompIso (w ≫ j) w j rfl).inv.app N) ≫
      (derivedAdjunction (w ≫ j)).counit.app N =
    (Scheme.Modules.derivedPullbackComp w j).inv.app (R[j].obj (R[w].obj N)) ≫
      L[w].map ((derivedAdjunction j).counit.app (R[w].obj N)) ≫
        (derivedAdjunction w).counit.app N := by
  exact Scheme.Modules.derivedPushforwardCompIso_inv_counit w j N

/-- Compatibility of the structure-sheaf frame with composing affine maps. -/
theorem isSchemeAffinePullSingle_comp_structureSheafFrame {Z : Scheme.{u}} {B B' : Type u}
    [CommRing B] [CommRing B']
    (w : Spec (CommRingCat.of B') ⟶ Spec (CommRingCat.of B))
    (k : Spec (CommRingCat.of B) ⟶ Z) :
    L[w].map (isSchemeAffinePullSingle k (-1) (structureSheafFrame k)) ≫
        isSchemeAffinePullSingle w (-1) (affineUnitFrame w) =
      (Scheme.Modules.derivedPullbackComp w k).hom.app
          ((D[Z, -1]).obj (SheafOfModules.unit Z.ringCatSheaf)) ≫
        isSchemeAffinePullSingle (w ≫ k) (-1) (structureSheafFrame (w ≫ k)) := by
  have hc := isSchemeAffinePullSingle_comp w k (-1) (structureSheafFrame k) (affineUnitFrame w)
  rw [structureSheafFrame_comp w k] at hc
  exact hc

/-- The square comparison is compatible with the pullback composition isomorphism. -/
theorem derivedPullbackSquareIso_comp_commSq {X Y X' Y' : Scheme.{u}}
    {i : Y ⟶ X} {j : X' ⟶ X} {k : Y' ⟶ Y} {i' : Y' ⟶ X'}
    (h : CommSq k i' i j) (K : DerivedCategory X.Modules) :
    (Scheme.Modules.derivedPullbackSquareIso i i' j k h).hom.app K ≫
        (Scheme.Modules.derivedPullbackComp k i).hom.app K =
      (Scheme.Modules.derivedPullbackComp i' j).hom.app K ≫
        (eqToIso (congrArg (fun m : Y' ⟶ X => L[m]) h.w.symm)).hom.app K := by
  have h' : Scheme.Modules.derivedPullbackSquareIso i i' j k h =
      Scheme.Modules.derivedPullbackComp i' j ≪≫
        eqToIso (congrArg (fun j : Y' ⟶ X => L[j]) h.w.symm) ≪≫
        (Scheme.Modules.derivedPullbackComp k i).symm := rfl
  exact comp_symm_app h' K

/-- Associativity of the derived pullback composition isomorphism at an object. -/
theorem derivedPullbackComp_assoc_app {W X Y Z : Scheme.{u}}
    (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z) (K : DerivedCategory Z.Modules) :
    (Scheme.Modules.derivedPullbackComp a b).hom.app (L[c].obj K) ≫
        (Scheme.Modules.derivedPullbackComp (a ≫ b) c).hom.app K =
      L[a].map ((Scheme.Modules.derivedPullbackComp b c).hom.app K) ≫
        (Scheme.Modules.derivedPullbackComp a (b ≫ c)).hom.app K := by
  have h := NatTrans.congr_app (Scheme.Modules.derivedPullbackComp_assoc a b c) K
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_inv_app, Category.id_comp] at h
  exact h

/-- Transporting the derived pullback composition along an equality of morphisms. -/
theorem derivedPullbackComp_transport {P : Scheme.{u}} {B B' : Type u}
    [CommRing B] [CommRing B']
    (w : Spec (CommRingCat.of B') ⟶ Spec (CommRingCat.of B))
    {f g : Spec (CommRingCat.of B) ⟶ P} (hfg : f = g)
    (K : DerivedCategory P.Modules) :
    (Scheme.Modules.derivedPullbackComp w f).hom.app K ≫
        (transportNatTrans (congrArg (fun m : Spec (CommRingCat.of B') ⟶ P => L[m])
          (congrArg (fun m => w ≫ m) hfg))).app K =
      L[w].map ((transportNatTrans (congrArg (fun m : Spec (CommRingCat.of B) ⟶ P => L[m]) hfg)).app K) ≫
        (Scheme.Modules.derivedPullbackComp w g).hom.app K := by
  cases hfg
  simp only [transportNatTrans_app]
  simp

/-- Along an isomorphism of affine schemes the comparison `directImageReindex` is an
isomorphism. -/
theorem directImageReindex_isIso {X : Scheme.{u}} {B B' : Type u} [CommRing B] [CommRing B']
    (w : Spec (CommRingCat.of B') ⟶ Spec (CommRingCat.of B)) [IsIso w]
    (j : Spec (CommRingCat.of B) ⟶ X) (j' : Spec (CommRingCat.of B') ⟶ X)
    (hw : w ≫ j = j') : IsIso (directImageReindex w j j' hw) := by
  let N : DerivedCategory (Spec (CommRingCat.of B)).Modules :=
    (D[Spec (CommRingCat.of B), -1]).obj
      ((tilde.functor (CommRingCat.of B)).obj (ModuleCat.of B (ULift.{u} B)))
  let N' : DerivedCategory (Spec (CommRingCat.of B')).Modules :=
    (D[Spec (CommRingCat.of B'), -1]).obj
      ((tilde.functor (CommRingCat.of B')).obj (ModuleCat.of B' (ULift.{u} B')))
  let pull_w : L[w].obj N ⟶ N' :=
    isSchemeAffinePullSingle w (-1) (affineUnitFrame w)
  let u_w : N ⟶ R[w].obj N' :=
    (derivedAdjunction w).homEquiv N N' pull_w
  let cwj : R[j'] ≅ R[w] ⋙ R[j] :=
    Scheme.Modules.derivedPushforwardCompIso j' w j hw
  have hReindex : directImageReindex w j j' hw =
      R[j].map u_w ≫ cwj.inv.app N' :=
    directImageReindex_eq w j j' hw
  rw [hReindex]
  haveI : Flat w := inferInstance
  have hPullw : IsIso pull_w :=
    isSchemeAffinePullSingle_isIso w (-1) (affineUnitFrame w)
  have hw_inv : inv w ≫ w = 𝟙 (Spec (CommRingCat.of B)) := (asIso w).inv_hom_id
  have hw_hom : w ≫ inv w = 𝟙 (Spec (CommRingCat.of B')) := (asIso w).hom_inv_id
  have h1 : L[w] ⋙ L[inv w] ≅ 𝟭 _ :=
    Scheme.Modules.derivedPullbackComp (inv w) w ≪≫
      eqToIso (congrArg (fun f : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of B) => L[f]) hw_inv) ≪≫
      schemeDerivedPullbackId (Spec (CommRingCat.of B))
  have h2 : L[inv w] ⋙ L[w] ≅ 𝟭 _ :=
    Scheme.Modules.derivedPullbackComp w (inv w) ≪≫
      eqToIso (congrArg (fun f : Spec (CommRingCat.of B') ⟶ Spec (CommRingCat.of B') => L[f]) hw_hom) ≪≫
      schemeDerivedPullbackId (Spec (CommRingCat.of B'))
  haveI : L[w].Faithful := Functor.Faithful.of_comp_iso h1
  haveI : L[inv w].Faithful := Functor.Faithful.of_comp_iso h2
  haveI : L[w].Full := Functor.Full.of_comp_faithful_iso h1
  haveI huw : IsIso u_w := by
    dsimp only [u_w]
    rw [Adjunction.homEquiv_unit]
    infer_instance
  haveI : IsIso (R[j].map u_w) := Functor.map_isIso R[j] u_w
  haveI : IsIso (cwj.inv.app N') := by
    rw [← CategoryTheory.Iso.app_inv]
    infer_instance
  infer_instance

/-- The square comparison along the reindexed model, evaluated at an object, is the composite
of the pullback composition isomorphism, the transport of the commutativity equality and the
inverse pullback composition isomorphism. -/
theorem derivedPullbackSquareIso_hom_app_right {Z P X : Scheme.{u}} {B B' : Type u}
    [CommRing B] [CommRing B']
    (σ : Z ⟶ P) (a : X ⟶ P)
    (w : Spec (CommRingCat.of B') ⟶ Spec (CommRingCat.of B))
    (j : Spec (CommRingCat.of B) ⟶ X) (k : Spec (CommRingCat.of B) ⟶ Z)
    (h' : CommSq (w ≫ k) (w ≫ j) σ a)
    (X0 : DerivedCategory P.Modules) :
    (Scheme.Modules.derivedPullbackSquareIso σ (w ≫ j) a (w ≫ k) h').hom.app X0 =
      (Scheme.Modules.derivedPullbackComp (w ≫ j) a :
          L[a] ⋙ L[w ≫ j] ≅ L[w ≫ (j ≫ a)]).hom.app X0 ≫
        (transportNatTrans (congrArg (fun m : Spec (CommRingCat.of B') ⟶ P => L[m])
          h'.w.symm) :
            L[w ≫ (j ≫ a)] ⟶ L[w ≫ (k ≫ σ)]).app X0 ≫
        (Scheme.Modules.derivedPullbackComp (w ≫ k) σ :
          L[σ] ⋙ L[w ≫ k] ≅ L[w ≫ (k ≫ σ)]).inv.app X0 := by
  have hAbs2 : ∀ {F G P' Q :
        DerivedCategory P.Modules ⥤ DerivedCategory (Spec (CommRingCat.of B')).Modules}
      (u : F ≅ P') (e : P' = Q) (v : G ≅ Q) (M : DerivedCategory P.Modules),
      (u ≪≫ eqToIso e ≪≫ v.symm).hom.app M =
        u.hom.app M ≫ (transportNatTrans e).app M ≫ v.inv.app M := by
    intro F G P' Q u e v M
    subst e
    simp
  have hsq : Scheme.Modules.derivedPullbackSquareIso σ (w ≫ j) a (w ≫ k) h' =
      Scheme.Modules.derivedPullbackComp (w ≫ j) a ≪≫
        eqToIso (congrArg (fun m : Spec (CommRingCat.of B') ⟶ P => L[m]) h'.w.symm) ≪≫
        (Scheme.Modules.derivedPullbackComp (w ≫ k) σ).symm := rfl
  rw [hsq]
  exact hAbs2
    (u := (Scheme.Modules.derivedPullbackComp (w ≫ j) a :
      L[a] ⋙ L[w ≫ j] ≅ L[w ≫ (j ≫ a)]))
    (e := congrArg (fun m : Spec (CommRingCat.of B') ⟶ P => L[m]) h'.w.symm)
    (v := (Scheme.Modules.derivedPullbackComp (w ≫ k) σ :
      L[σ] ⋙ L[w ≫ k] ≅ L[w ≫ (k ≫ σ)])) X0

/-- The square comparison for the original model, evaluated at an object, is the composite of the
pullback composition isomorphism, the transport of the commutativity equality and the inverse
pullback composition isomorphism. -/
theorem derivedPullbackSquareIso_hom_app_left {Z P X : Scheme.{u}} {B B' : Type u}
    [CommRing B] [CommRing B']
    (σ : Z ⟶ P) (a : X ⟶ P)
    (w : Spec (CommRingCat.of B') ⟶ Spec (CommRingCat.of B))
    (j : Spec (CommRingCat.of B) ⟶ X) (k : Spec (CommRingCat.of B) ⟶ Z)
    (h : CommSq k j σ a) (X0 : DerivedCategory P.Modules) :
    (Scheme.Modules.derivedPullbackSquareIso σ j a k h).hom.app X0 =
      (Scheme.Modules.derivedPullbackComp j a).hom.app X0 ≫
        (transportNatTrans (congrArg (fun m : Spec (CommRingCat.of B) ⟶ P => L[m])
          h.w.symm)).app X0 ≫
        (Scheme.Modules.derivedPullbackComp k σ).inv.app X0 := by
  have hAbs1 : ∀ {F G P' Q :
        DerivedCategory P.Modules ⥤ DerivedCategory (Spec (CommRingCat.of B)).Modules}
      (u : F ≅ P') (e : P' = Q) (v : G ≅ Q) (M : DerivedCategory P.Modules),
      (u ≪≫ eqToIso e ≪≫ v.symm).hom.app M =
        u.hom.app M ≫ (transportNatTrans e).app M ≫ v.inv.app M := by
    intro F G P' Q u e v M
    subst e
    simp
  have hsq : Scheme.Modules.derivedPullbackSquareIso σ j a k h =
      Scheme.Modules.derivedPullbackComp j a ≪≫
        eqToIso (congrArg (fun m : Spec (CommRingCat.of B) ⟶ P => L[m]) h.w.symm) ≪≫
        (Scheme.Modules.derivedPullbackComp k σ).symm := rfl
  rw [hsq]
  exact hAbs1 _ _ _ X0

/-- Applying the direct image along `w` to the square comparison spreads it into the three
component maps. -/
theorem derivedPullbackSquareIso_map {Z P X : Scheme.{u}} {B B' : Type u}
    [CommRing B] [CommRing B']
    (σ : Z ⟶ P) (a : X ⟶ P)
    (w : Spec (CommRingCat.of B') ⟶ Spec (CommRingCat.of B))
    (j : Spec (CommRingCat.of B) ⟶ X) (k : Spec (CommRingCat.of B) ⟶ Z)
    (h : CommSq k j σ a) (X0 : DerivedCategory P.Modules) :
    L[w].map ((Scheme.Modules.derivedPullbackSquareIso σ j a k h).hom.app X0) =
      L[w].map ((Scheme.Modules.derivedPullbackComp j a).hom.app X0) ≫
        L[w].map ((transportNatTrans (congrArg (fun m : Spec (CommRingCat.of B) ⟶ P => L[m])
          h.w.symm)).app X0) ≫
        L[w].map ((Scheme.Modules.derivedPullbackComp k σ).inv.app X0) := by
  rw [derivedPullbackSquareIso_hom_app_left σ a w j k h X0]
  simp only [Functor.map_comp]

/-- Naturality of the transport along an equality of morphisms for the derived pullback
composition, stated with the reindexed commutativity equality. -/
theorem derivedPullbackComp_transport_cancel {Z P X : Scheme.{u}} {B B' : Type u}
    [CommRing B] [CommRing B']
    (σ : Z ⟶ P) (a : X ⟶ P)
    (w : Spec (CommRingCat.of B') ⟶ Spec (CommRingCat.of B))
    (j : Spec (CommRingCat.of B) ⟶ X) (k : Spec (CommRingCat.of B) ⟶ Z)
    (h : CommSq k j σ a) (h' : CommSq (w ≫ k) (w ≫ j) σ a)
    (X0 : DerivedCategory P.Modules) :
    (Scheme.Modules.derivedPullbackComp w (j ≫ a) :
        L[j ≫ a] ⋙ L[w] ≅ L[w ≫ (j ≫ a)]).hom.app X0 ≫
      (transportNatTrans (congrArg (fun m : Spec (CommRingCat.of B') ⟶ P => L[m])
        h'.w.symm) :
          L[w ≫ (j ≫ a)] ⟶ L[w ≫ (k ≫ σ)]).app X0 =
    L[w].map ((transportNatTrans (congrArg (fun m : Spec (CommRingCat.of B) ⟶ P => L[m])
        h.w.symm)).app X0) ≫
      (Scheme.Modules.derivedPullbackComp w (k ≫ σ) :
        L[k ≫ σ] ⋙ L[w] ≅ L[w ≫ (k ≫ σ)]).hom.app X0 := by
  have tnt_congr : ∀ {F G :
        DerivedCategory P.Modules ⥤ DerivedCategory (Spec (CommRingCat.of B')).Modules}
      (e1 e2 : F = G), transportNatTrans e1 = transportNatTrans e2 := by
    intro F G e1 e2
    apply NatTrans.ext
    funext M
    simp only [transportNatTrans_app]
  have hT2 := congrArg
    (fun τ : L[w ≫ (j ≫ a)] ⟶ L[w ≫ (k ≫ σ)] => τ.app X0)
    (tnt_congr (F := L[w ≫ (j ≫ a)]) (G := L[w ≫ (k ≫ σ)])
      (congrArg (fun m : Spec (CommRingCat.of B') ⟶ P => L[m]) h'.w.symm)
      (congrArg (fun m : Spec (CommRingCat.of B') ⟶ P => L[m])
        (congrArg (fun m : Spec (CommRingCat.of B) ⟶ P => w ≫ m) h.w.symm)))
  rw [hT2]
  exact derivedPullbackComp_transport w h.w.symm X0

/-- The inverse pullback composition along the reindexed side cancels the direct image
composition. -/
theorem derivedPullbackComp_square_inv {Z P X : Scheme.{u}} {B B' : Type u}
    [CommRing B] [CommRing B']
    (σ : Z ⟶ P) (a : X ⟶ P)
    (w : Spec (CommRingCat.of B') ⟶ Spec (CommRingCat.of B))
    (j : Spec (CommRingCat.of B) ⟶ X) (k : Spec (CommRingCat.of B) ⟶ Z)
    (h : CommSq k j σ a) (h' : CommSq (w ≫ k) (w ≫ j) σ a)
    (X0 : DerivedCategory P.Modules) :
    L[w].map ((Scheme.Modules.derivedPullbackComp k σ).inv.app X0) ≫
        (Scheme.Modules.derivedPullbackComp w k).hom.app (L[σ].obj X0) =
      (Scheme.Modules.derivedPullbackComp w (k ≫ σ) :
          L[k ≫ σ] ⋙ L[w] ≅ L[w ≫ (k ≫ σ)]).hom.app X0 ≫
        (Scheme.Modules.derivedPullbackComp (w ≫ k) σ :
          L[σ] ⋙ L[w ≫ k] ≅ L[w ≫ (k ≫ σ)]).inv.app X0 := by
  have hassoc := derivedPullbackComp_assoc_app w k σ X0
  have hvkw_am :
      L[w].map ((Scheme.Modules.derivedPullbackComp k σ).inv.app X0) ≫
        L[w].map ((Scheme.Modules.derivedPullbackComp k σ).hom.app X0) =
          𝟙 (L[w].obj (L[k ≫ σ].obj X0)) := by
    rw [← Functor.map_comp, Iso.inv_hom_id_app]
    exact CategoryTheory.Functor.map_id L[w] ((L[k ≫ σ]).obj X0)
  have hvi_khom :
      (Scheme.Modules.derivedPullbackComp (w ≫ k) σ :
        L[σ] ⋙ L[w ≫ k] ≅ L[w ≫ (k ≫ σ)]).inv.app X0 ≫
      (Scheme.Modules.derivedPullbackComp (w ≫ k) σ :
        L[σ] ⋙ L[w ≫ k] ≅ L[w ≫ (k ≫ σ)]).hom.app X0 =
        𝟙 (L[w ≫ (k ≫ σ)].obj X0) :=
    Iso.inv_hom_id_app
      (Scheme.Modules.derivedPullbackComp (w ≫ k) σ :
        L[σ] ⋙ L[w ≫ k] ≅ L[w ≫ (k ≫ σ)]) X0
  have hkhom_vi :
      (Scheme.Modules.derivedPullbackComp (w ≫ k) σ :
        L[σ] ⋙ L[w ≫ k] ≅ L[w ≫ (k ≫ σ)]).hom.app X0 ≫
      (Scheme.Modules.derivedPullbackComp (w ≫ k) σ :
        L[σ] ⋙ L[w ≫ k] ≅ L[w ≫ (k ≫ σ)]).inv.app X0 =
        𝟙 ((L[σ] ⋙ L[w ≫ k]).obj X0) :=
    Iso.hom_inv_id_app
      (Scheme.Modules.derivedPullbackComp (w ≫ k) σ :
        L[σ] ⋙ L[w ≫ k] ≅ L[w ≫ (k ≫ σ)]) X0
  have hcancel : ∀ {A B D E : DerivedCategory (Spec (CommRingCat.of B')).Modules}
      (vkw : A ⟶ B) (aM : B ⟶ A) (gk : B ⟶ E) (ckHom : A ⟶ D)
      (vi : D ⟶ E) (khom : E ⟶ D),
      vkw ≫ aM = 𝟙 A → vi ≫ khom = 𝟙 D →
      khom ≫ vi = 𝟙 E → gk ≫ khom = aM ≫ ckHom →
      vkw ≫ gk = ckHom ≫ vi := by
    intro A B D E vkw aM gk ckHom vi khom hv hvi hkh hass
    calc vkw ≫ gk
        = (vkw ≫ gk) ≫ (khom ≫ vi) := by rw [hkh, Category.comp_id]
      _ = vkw ≫ (gk ≫ khom) ≫ vi := by simp only [Category.assoc]
      _ = vkw ≫ (aM ≫ ckHom) ≫ vi := by rw [hass]
      _ = (vkw ≫ aM) ≫ ckHom ≫ vi := by simp only [Category.assoc]
      _ = ckHom ≫ vi := by rw [hv, Category.id_comp]
  exact hcancel
    (L[w].map ((Scheme.Modules.derivedPullbackComp k σ).inv.app X0))
    (L[w].map ((Scheme.Modules.derivedPullbackComp k σ).hom.app X0))
    ((Scheme.Modules.derivedPullbackComp w k).hom.app (L[σ].obj X0))
    ((Scheme.Modules.derivedPullbackComp w (k ≫ σ) :
        L[k ≫ σ] ⋙ L[w] ≅ L[w ≫ (k ≫ σ)]).hom.app X0)
    ((Scheme.Modules.derivedPullbackComp (w ≫ k) σ :
        L[σ] ⋙ L[w ≫ k] ≅ L[w ≫ (k ≫ σ)]).inv.app X0)
    ((Scheme.Modules.derivedPullbackComp (w ≫ k) σ :
        L[σ] ⋙ L[w ≫ k] ≅ L[w ≫ (k ≫ σ)]).hom.app X0)
    hvkw_am hvi_khom hkhom_vi hassoc

/-- The square comparison of the reindexed model is the reindexing of the square comparison of
the original model. -/
theorem directImageReindex_isoId {Z P X : Scheme.{u}} {B B' : Type u} [CommRing B] [CommRing B']
    (σ : Z ⟶ P) (a : X ⟶ P)
    (w : Spec (CommRingCat.of B') ⟶ Spec (CommRingCat.of B))
    (j : Spec (CommRingCat.of B) ⟶ X) (k : Spec (CommRingCat.of B) ⟶ Z)
    (h : CommSq k j σ a) (h' : CommSq (w ≫ k) (w ≫ j) σ a)
    (X0 : DerivedCategory P.Modules) :
    (Scheme.Modules.derivedPullbackComp w j).inv.app (L[a].obj X0) ≫
      L[w].map ((Scheme.Modules.derivedPullbackSquareIso σ j a k h).hom.app X0) ≫
      (Scheme.Modules.derivedPullbackComp w k).hom.app (L[σ].obj X0) =
      (Scheme.Modules.derivedPullbackSquareIso σ (w ≫ j) a (w ≫ k) h').hom.app X0 := by
  have h1 : (Scheme.Modules.derivedPullbackComp w j).hom.app (L[a].obj X0) ≫
        (Scheme.Modules.derivedPullbackComp (w ≫ j) a :
          L[a] ⋙ L[w ≫ j] ≅ L[w ≫ (j ≫ a)]).hom.app X0 =
      L[w].map ((Scheme.Modules.derivedPullbackComp j a).hom.app X0) ≫
        (Scheme.Modules.derivedPullbackComp w (j ≫ a) :
          L[j ≫ a] ⋙ L[w] ≅ L[w ≫ (j ≫ a)]).hom.app X0 :=
    derivedPullbackComp_assoc_app w j a X0
  have h2 : (Scheme.Modules.derivedPullbackComp w (j ≫ a) :
          L[j ≫ a] ⋙ L[w] ≅ L[w ≫ (j ≫ a)]).hom.app X0 ≫
        (transportNatTrans (congrArg (fun m : Spec (CommRingCat.of B') ⟶ P => L[m])
          h'.w.symm) :
            L[w ≫ (j ≫ a)] ⟶ L[w ≫ (k ≫ σ)]).app X0 =
      L[w].map ((transportNatTrans (congrArg (fun m : Spec (CommRingCat.of B) ⟶ P => L[m])
        h.w.symm)).app X0) ≫
        (Scheme.Modules.derivedPullbackComp w (k ≫ σ) :
          L[k ≫ σ] ⋙ L[w] ≅ L[w ≫ (k ≫ σ)]).hom.app X0 :=
    derivedPullbackComp_transport_cancel σ a w j k h h' X0
  have h3 : L[w].map ((Scheme.Modules.derivedPullbackComp k σ).inv.app X0) ≫
        (Scheme.Modules.derivedPullbackComp w k).hom.app (L[σ].obj X0) =
      (Scheme.Modules.derivedPullbackComp w (k ≫ σ) :
          L[k ≫ σ] ⋙ L[w] ≅ L[w ≫ (k ≫ σ)]).hom.app X0 ≫
        (Scheme.Modules.derivedPullbackComp (w ≫ k) σ :
          L[σ] ⋙ L[w ≫ k] ≅ L[w ≫ (k ≫ σ)]).inv.app X0 :=
    derivedPullbackComp_square_inv σ a w j k h h' X0
  have hinv : (Scheme.Modules.derivedPullbackComp w j).inv.app (L[a].obj X0) ≫
      (Scheme.Modules.derivedPullbackComp w j).hom.app (L[a].obj X0) =
        𝟙 (L[w ≫ j].obj (L[a].obj X0)) :=
    Iso.inv_hom_id_app (Scheme.Modules.derivedPullbackComp w j) (L[a].obj X0)
  have hmain := squareReindexAlgebra
    (g := (Scheme.Modules.derivedPullbackComp w j).hom.app (L[a].obj X0))
    (u := (Scheme.Modules.derivedPullbackComp (w ≫ j) a :
      L[a] ⋙ L[w ≫ j] ≅ L[w ≫ (j ≫ a)]).hom.app X0)
    (t2 := (transportNatTrans (congrArg (fun m : Spec (CommRingCat.of B') ⟶ P => L[m])
      h'.w.symm) : L[w ≫ (j ≫ a)] ⟶ L[w ≫ (k ≫ σ)]).app X0)
    (vi := (Scheme.Modules.derivedPullbackComp (w ≫ k) σ :
      L[σ] ⋙ L[w ≫ k] ≅ L[w ≫ (k ≫ σ)]).inv.app X0)
    (x := L[w].map ((Scheme.Modules.derivedPullbackComp j a).hom.app X0))
    (t1w := L[w].map ((transportNatTrans (congrArg
      (fun m : Spec (CommRingCat.of B) ⟶ P => L[m]) h.w.symm)).app X0))
    (vkw := L[w].map ((Scheme.Modules.derivedPullbackComp k σ).inv.app X0))
    (gk := (Scheme.Modules.derivedPullbackComp w k).hom.app (L[σ].obj X0))
    (cj := (Scheme.Modules.derivedPullbackComp w (j ≫ a) :
      L[j ≫ a] ⋙ L[w] ≅ L[w ≫ (j ≫ a)]).hom.app X0)
    (ckHom := (Scheme.Modules.derivedPullbackComp w (k ≫ σ) :
      L[k ≫ σ] ⋙ L[w] ≅ L[w ≫ (k ≫ σ)]).hom.app X0)
    (invγ := (Scheme.Modules.derivedPullbackComp w j).inv.app (L[a].obj X0))
    h1 h2 h3 hinv
  rw [derivedPullbackSquareIso_map σ a w j k h X0,
    derivedPullbackSquareIso_hom_app_right σ a w j k h' X0]
  simpa only [Category.assoc] using hmain

/-- The transformed base-change maps of the derived direct images agree after reindexing along
`w`, evaluated on the single sheaf in degree `-1`. -/
theorem directImageReindex_baseChange_core {Z P X : Scheme.{u}} {B B' : Type u}
    [CommRing B] [CommRing B']
    (σ : Z ⟶ P) (a : X ⟶ P)
    (w : Spec (CommRingCat.of B') ⟶ Spec (CommRingCat.of B)) [IsIso w]
    (j : Spec (CommRingCat.of B) ⟶ X) (k : Spec (CommRingCat.of B) ⟶ Z)
    (h : CommSq k j σ a) (h' : CommSq (w ≫ k) (w ≫ j) σ a) :
    (Scheme.Modules.derivedPushforwardBaseChange σ j a k h).app
        ((D[Z, -1]).obj (SheafOfModules.unit Z.ringCatSheaf)) ≫
      R[j].map (isSchemeAffinePullSingle k (-1) (structureSheafFrame k)) ≫
      R[j].map ((derivedAdjunction w).homEquiv
        ((D[Spec (CommRingCat.of B), -1]).obj
          ((tilde.functor (CommRingCat.of B)).obj (ModuleCat.of B (ULift.{u} B))))
        ((D[Spec (CommRingCat.of B'), -1]).obj
          ((tilde.functor (CommRingCat.of B')).obj (ModuleCat.of B' (ULift.{u} B'))))
        (isSchemeAffinePullSingle w (-1) (affineUnitFrame w))) ≫
      (Scheme.Modules.derivedPushforwardCompIso (w ≫ j) w j rfl).inv.app
        ((D[Spec (CommRingCat.of B'), -1]).obj
          ((tilde.functor (CommRingCat.of B')).obj (ModuleCat.of B' (ULift.{u} B')))) =
    (Scheme.Modules.derivedPushforwardBaseChange σ (w ≫ j) a (w ≫ k) h').app
        ((D[Z, -1]).obj (SheafOfModules.unit Z.ringCatSheaf)) ≫
      R[w ≫ j].map (isSchemeAffinePullSingle (w ≫ k) (-1) (structureSheafFrame (w ≫ k))) := by
  exact directImageBaseChange_reindex_core
    (Lσ := L[σ]) (Rσ := R[σ]) (adjσ := derivedAdjunction σ)
    (La := L[a])
    (Lj := L[j]) (Rj := R[j]) (adjj := derivedAdjunction j)
    (Lj' := L[w ≫ j]) (Rj' := R[w ≫ j]) (adjj' := derivedAdjunction (w ≫ j))
    (Lw := L[w]) (Rw := R[w]) (adjw := derivedAdjunction w)
    (Lk := L[k]) (Lk' := L[w ≫ k])
    (α₁ := Scheme.Modules.derivedPullbackSquareIso σ j a k h)
    (α₂ := Scheme.Modules.derivedPullbackSquareIso σ (w ≫ j) a (w ≫ k) h')
    (γ := Scheme.Modules.derivedPullbackComp w j)
    (γk := Scheme.Modules.derivedPullbackComp w k)
    (cwj := Scheme.Modules.derivedPushforwardCompIso (w ≫ j) w j rfl)
    (M := (D[Z, -1]).obj (SheafOfModules.unit Z.ringCatSheaf))
    (N := (D[Spec (CommRingCat.of B), -1]).obj
      ((tilde.functor (CommRingCat.of B)).obj (ModuleCat.of B (ULift.{u} B))))
    (N' := (D[Spec (CommRingCat.of B'), -1]).obj
      ((tilde.functor (CommRingCat.of B')).obj (ModuleCat.of B' (ULift.{u} B'))))
    (pull_k := isSchemeAffinePullSingle k (-1) (structureSheafFrame k))
    (pull_k' := isSchemeAffinePullSingle (w ≫ k) (-1) (structureSheafFrame (w ≫ k)))
    (pull_w := isSchemeAffinePullSingle w (-1) (affineUnitFrame w))
    (u_w := (derivedAdjunction w).homEquiv
      ((D[Spec (CommRingCat.of B), -1]).obj
        ((tilde.functor (CommRingCat.of B)).obj (ModuleCat.of B (ULift.{u} B))))
      ((D[Spec (CommRingCat.of B'), -1]).obj
        ((tilde.functor (CommRingCat.of B')).obj (ModuleCat.of B' (ULift.{u} B'))))
      (isSchemeAffinePullSingle w (-1) (affineUnitFrame w)))
    (d1 := (Scheme.Modules.derivedPushforwardBaseChange σ j a k h).app
      ((D[Z, -1]).obj (SheafOfModules.unit Z.ringCatSheaf)))
    (d2 := (Scheme.Modules.derivedPushforwardBaseChange σ (w ≫ j) a (w ≫ k) h').app
      ((D[Z, -1]).obj (SheafOfModules.unit Z.ringCatSheaf)))
    (hBC1 := directImageBaseChange_counit_eq σ j a k h
      ((D[Z, -1]).obj (SheafOfModules.unit Z.ringCatSheaf)))
    (hBC2 := directImageBaseChange_counit_eq σ (w ≫ j) a (w ≫ k) h'
      ((D[Z, -1]).obj (SheafOfModules.unit Z.ringCatSheaf)))
    (hcomp := derivedPushforwardCompIso_inv_counit_app w j
      ((D[Spec (CommRingCat.of B'), -1]).obj
        ((tilde.functor (CommRingCat.of B')).obj (ModuleCat.of B' (ULift.{u} B')))))
    (hpull := isSchemeAffinePullSingle_comp_structureSheafFrame w k)
    (hu_w := adjunction_homEquiv_counit (derivedAdjunction w)
      (isSchemeAffinePullSingle w (-1) (affineUnitFrame w)))
    (hIsoId := directImageReindex_isoId (σ := σ) (a := a) (w := w) (j := j) (k := k)
      (h := h) (h' := h')
      (R[σ].obj ((D[Z, -1]).obj (SheafOfModules.unit Z.ringCatSheaf))))

/-- Along an isomorphism of affine schemes, the base change map of the structure sheaf for the
composite model `w ≫ k` and `w ≫ j` agrees with the one for `k` and `j`. -/
theorem directImageReindex_baseChange_eq {Z P X : Scheme.{u}} {B B' : Type u}
    [CommRing B] [CommRing B']
    (σ : Z ⟶ P) (a : X ⟶ P)
    (w : Spec (CommRingCat.of B') ⟶ Spec (CommRingCat.of B)) [IsIso w]
    (j : Spec (CommRingCat.of B) ⟶ X) (k : Spec (CommRingCat.of B) ⟶ Z)
    (h : CommSq k j σ a) (h' : CommSq (w ≫ k) (w ≫ j) σ a) :
    directImageBaseChange σ j a k h (-1)
        (N := (tilde.functor (CommRingCat.of B)).obj (ModuleCat.of B (ULift.{u} B)))
        (structureSheafFrame k) ≫ directImageReindex w j (w ≫ j) rfl =
      directImageBaseChange σ (w ≫ j) a (w ≫ k) h' (-1)
        (N := (tilde.functor (CommRingCat.of B')).obj (ModuleCat.of B' (ULift.{u} B')))
        (structureSheafFrame (w ≫ k)) := by
  have hb1 : directImageBaseChange σ j a k h (-1)
      (N := (tilde.functor (CommRingCat.of B)).obj (ModuleCat.of B (ULift.{u} B)))
      (structureSheafFrame k) =
      (Scheme.Modules.derivedPushforwardBaseChange σ j a k h).app
          ((D[Z, -1]).obj (SheafOfModules.unit Z.ringCatSheaf)) ≫
        R[j].map (isSchemeAffinePullSingle k (-1) (structureSheafFrame k)) :=
    directImageBaseChange_eq σ j a k h (-1) (structureSheafFrame k)
  have hb2 : directImageBaseChange σ (w ≫ j) a (w ≫ k) h' (-1)
      (N := (tilde.functor (CommRingCat.of B')).obj (ModuleCat.of B' (ULift.{u} B')))
      (structureSheafFrame (w ≫ k)) =
      (Scheme.Modules.derivedPushforwardBaseChange σ (w ≫ j) a (w ≫ k) h').app
          ((D[Z, -1]).obj (SheafOfModules.unit Z.ringCatSheaf)) ≫
        R[w ≫ j].map (isSchemeAffinePullSingle (w ≫ k) (-1) (structureSheafFrame (w ≫ k))) :=
    directImageBaseChange_eq σ (w ≫ j) a (w ≫ k) h' (-1) (structureSheafFrame (w ≫ k))
  have hr : directImageReindex w j (w ≫ j) rfl =
      R[j].map ((derivedAdjunction w).homEquiv
        ((D[Spec (CommRingCat.of B), -1]).obj
          ((tilde.functor (CommRingCat.of B)).obj (ModuleCat.of B (ULift.{u} B))))
        ((D[Spec (CommRingCat.of B'), -1]).obj
          ((tilde.functor (CommRingCat.of B')).obj (ModuleCat.of B' (ULift.{u} B'))))
        (isSchemeAffinePullSingle w (-1) (affineUnitFrame w))) ≫
        (Scheme.Modules.derivedPushforwardCompIso (w ≫ j) w j rfl).inv.app
          ((D[Spec (CommRingCat.of B'), -1]).obj
            ((tilde.functor (CommRingCat.of B')).obj (ModuleCat.of B' (ULift.{u} B')))) :=
    directImageReindex_eq w j (w ≫ j) rfl
  rw [hb1, hb2, hr]
  exact (Category.assoc _ _ _).trans
    (directImageReindex_baseChange_core (σ := σ) (a := a) (w := w) (j := j) (k := k)
      (h := h) (h' := h'))

/-- Along an isomorphism of affine schemes `directImageReindex` is an isomorphism, and it changes the
base change map of the structure sheaf for one affine model of a closed subscheme to the one for the
other. -/
theorem directImageReindex_baseChange {Z P X : Scheme.{u}} {B B' : Type u} [CommRing B] [CommRing B']
    (σ : Z ⟶ P) (a : X ⟶ P) (w : Spec (CommRingCat.of B') ⟶ Spec (CommRingCat.of B)) [IsIso w]
    (j : Spec (CommRingCat.of B) ⟶ X) (j' : Spec (CommRingCat.of B') ⟶ X) (hw : w ≫ j = j')
    (k : Spec (CommRingCat.of B) ⟶ Z) (k' : Spec (CommRingCat.of B') ⟶ Z) (hk : w ≫ k = k')
    (h : CommSq k j σ a) (h' : CommSq k' j' σ a) :
    IsIso (directImageReindex w j j' hw) ∧
      directImageBaseChange σ j a k h (-1) (N := (tilde.functor (CommRingCat.of B)).obj (ModuleCat.of B (ULift.{u} B)))
          (structureSheafFrame k) ≫ directImageReindex w j j' hw =
        directImageBaseChange σ j' a k' h' (-1) (N := (tilde.functor (CommRingCat.of B')).obj (ModuleCat.of B' (ULift.{u} B')))
          (structureSheafFrame k') := by
  constructor
  · exact directImageReindex_isIso w j j' hw
  · subst j'
    subst k'
    exact directImageReindex_baseChange_eq (σ := σ) (a := a) (w := w) (j := j) (k := k) (h := h) (h' := h')

end HodgeAtoms
