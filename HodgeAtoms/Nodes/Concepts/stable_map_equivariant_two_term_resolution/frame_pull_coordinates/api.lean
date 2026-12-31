module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_lift_laws.api
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_lift_laws.api
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_pair_basis
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_affine_sections.api
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_pair_independence
import Mathlib.Tactic.Choose

public noncomputable section
open CategoryTheory CategoryTheory.Sheaf Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory CategoryTheory.Pseudofunctor.StrongTrans

namespace HodgeAtoms

open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open MonoidalCategory CartesianMonoidalCategory

open scoped MonObj

attribute [local instance] FrameTestSystem.act

variable {S : Scheme.{0}} {X : StackInGroupoids.{0}} {B : SchPseudofunctor.{0}}
    {z : X.toSchPseudofunctor ⟶ B} {e : (schemeStack S).toSchPseudofunctor ⟶ B}
    {H : Grp (Over S)} {Y : StackInGroupoids.{0}}
    (F : FrameTestSystem z e H (FrameAffineTest.U (X := X)) FrameAffineTest.v)

local notation "base(" V ")" =>
  (@FrameAffineTest.mk _ (FrameSchemeChart.U V) (FrameSchemeChart.v V) (FrameSchemeChart.aff V))
local notation "along(" W "," g ")" =>
  (@FrameAffineTest.mk _ (FrameSchemeChart.U W) (Pseudofunctor.StrongTrans.vcomp (FrameSchemeChart.v W) g) (FrameSchemeChart.aff W))

set_option backward.isDefEq.respectTransparency false in
/-- Coordinates of an atlas module on all affine étale charts, identifying its restrictions with the prescribed comparison maps. -/
structure FrameAtlasCoordinates
    (M : DifferentialStackModules X) where
  a : ∀ V : FrameSchemeChart X, (structureSheafCommRing X.toSchPseudofunctor).obj.obj
    (op V.obj) ≃+* Γ(V.U, ⊤)
  E : ∀ V : FrameSchemeChart X, M.val.obj (op V.obj) ≃+ Γ((F.W base(V)).left, ⊤)
  smul : ∀ (V : FrameSchemeChart X) (c : (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).obj.obj
    (op V.obj)) x, E V (c • x) = (F.π base(V)).left.appTop.hom (a V c) * E V x
  eval : ∀ V c, a V (chartRingSection X V.obj c) = frameChartEvaluation V c
  change : ∀ (U V : FrameSchemeChart X) (d : U.obj ⟶ V.obj),
    ∃ f : F.W base(U) ⟶ F.W base(V), FrameSiteLift F U V d f ∧
      ∀ x, E U (M.val.map d.op x) = f.left.appTop.hom (E V x)

set_option backward.isDefEq.respectTransparency false in
/-- The atlas module of a cartesian presentation has coordinates for the fixed comparison system on all affine étale charts. -/
theorem frameTestAtlasCoordinates
    {P : StackInGroupoids.{0}} (hP : IsDeligneMumford P) (hX : IsDeligneMumford X)
    (q : P.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (L : P.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{1,0} z e)
    (θ : q ≅ L ≫ TauCeti.Stack.twoFiberProduct.fst.{1,0} z e)
    (hL : ∀ A : Scheme.{0}ᵒᵖ, (L.app ⟨A⟩).toFunctor.IsEquivalence)
    (hR : ∀ i : FrameAffineTest X, Nonempty (SpaceRep q i.v)) :
    Nonempty (FrameAtlasCoordinates F ((moduleDirectImage
      (inducedEtaleRingedToposMorphism q hX hP)).obj
      (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing P.toSchPseudofunctor))))) := by
  obtain ⟨a,E,hs,he,hc⟩ := frameTestFunctions F hP hX q L θ hL
    (fun V : FrameSchemeChart X => base(V)) (fun V => V.et) (fun V => hR base(V))
  refine ⟨a,E,hs,he,?_⟩
  intro U V d
  obtain ⟨f,k,b,hk,hb,hf,hr⟩ := hc U V d
  exact ⟨f,⟨k,b,hk,hf,hb⟩,hr⟩

variable {F} {M : DifferentialStackModules X} (C : FrameAtlasCoordinates F M)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (g : StackInGroupoids.Hom Y X)

set_option backward.isDefEq.respectTransparency false in
/-- Coordinates of a pulled atlas module on affine charts admitting a section pair, with restriction law and formula for every presentation by pulled sections. -/
structure FramePullCoordinates where
  E : ∀ W : FrameSchemeChart Y, frameHasSectionPair hX hY g W →
    ((dmModulePullback g hX hY).obj M).val.obj (op W.obj) ≃+ Γ((F.W along(W,g)).left, ⊤)
  smul : ∀ W h c x, E W h (chartRingSection Y W.obj c • x) =
    (F.π along(W,g)).left.appTop.hom (frameChartEvaluation W c) * E W h x
  gen : ∀ (W : FrameSchemeChart Y) h (V : FrameSchemeChart X) (s : (sectionPairPresheaf g V.obj hX hY).obj (op W.obj))
    (f : F.W along(W,g) ⟶ F.W base(V)), FramePairLift F hX hY g V W s f →
    ∀ x, E W h (framePullSection hX hY g M V W s x) = f.left.appTop.hom (C.E V x)
  restrict : ∀ (W : FrameSchemeChart Y) h (U : FrameSchemeChart Y) h' (d : U.obj ⟶ W.obj)
    (u : F.W along(U,g) ⟶ F.W along(W,g)), FrameChartLift F g U W d u →
    ∀ x, E U h' (((dmModulePullback g hX hY).obj M).val.map d.op x) = u.left.appTop.hom (E W h x)

set_option backward.isDefEq.respectTransparency false in
/-- Quasi-coherence extends atlas coordinates to the affine charts of any test stack over the atlas base which admit section pairs, independently of the chosen presentation. -/
theorem framePullCoordinatesExist
    (q : StackInGroupoids.Hom X (schemeStack S)) (hM : M.IsQuasicoherent) :
    Nonempty (FramePullCoordinates C hX hY g) := by
  classical
  have he (W : FrameSchemeChart Y) (V : FrameSchemeChart X)
      (s : (sectionPairPresheaf g V.obj hX hY).obj (op W.obj)) :
      ∃ a : ((dmModulePullback g hX hY).obj M).val.obj (op W.obj) ≃+ Γ((F.W along(W,g)).left, ⊤),
        (∀ c x, a (chartRingSection Y W.obj c • x) =
          (F.π along(W,g)).left.appTop.hom (frameChartEvaluation W c) * a x) ∧
        ∀ f : F.W along(W,g) ⟶ F.W base(V), FramePairLift F hX hY g V W s f →
          ∀ x, a (framePullSection hX hY g M V W s x) = f.left.appTop.hom (C.E V x) := by
    obtain ⟨f,hp,_,hf⟩ := framePairLiftExists F hX hY g V W s
    have : IsAffine (Over.mk (F.b base(V))).left := V.aff
    have := F.aff base(V)
    have : IsAffine (F.W base(V)).left := isAffine_of_isAffineHom (F.π base(V)).left
    obtain ⟨a,ha,hg⟩ := frameAffineSectionEquiv hX hY g M hM V W s _ rfl
      (F.π base(V)).left (F.π along(W,g)).left f.left hp (C.E V)
      (fun c x => (C.smul V (chartRingSection X V.obj c) x).trans
        (by rw [C.eval]; rfl))
    refine ⟨a,ha,fun u hu => ?_⟩
    have eq := frameTestArrowUnique hf hu
    exact eq ▸ hg
  choose a ha hg using he
  choose u hp hm hu using fun (U W : FrameSchemeChart Y) (d : U.obj ⟶ W.obj) =>
    frameChartLiftExists F g U W d
  have hr (W U : FrameSchemeChart Y) (d : U.obj ⟶ W.obj) (V : FrameSchemeChart X)
      (s : (sectionPairPresheaf g V.obj hX hY).obj (op W.obj)) :
      ∀ x, a U V ((sectionPairPresheaf g V.obj hX hY).map d.op s)
        (((dmModulePullback g hX hY).obj M).val.map d.op x) =
          (u U W d).left.appTop.hom (a W V s x) := by
    apply frameSectionRestriction hX hY g M hM V W s U d (F.π along(W,g)).left
      (F.π along(U,g)).left _ (hp U W d).w _ _ (ha W V s) (ha U V _)
    obtain ⟨f,_,_,hf⟩ := framePairLiftExists F hX hY g V W s
    intro x
    rw [hg U V _ _ (framePairLiftRestrict F hX hY g V W s U d hf (hu U W d)),hg W V s f hf]
    rfl
  have hc (W : FrameSchemeChart Y) (V U : FrameSchemeChart X) (d : V.obj ⟶ U.obj)
      (s : (sectionPairPresheaf g V.obj hX hY).obj (op W.obj)) :
      ∀ x, a W U (((sectionPairFunctor g hX hY).map d).hom.app (op W.obj) s) x = a W V s x := by
    apply frameSectionRefinement hX hY g M hM V W s U d (F.π along(W,g)).left
      _ _ (ha W U _) (ha W V s)
    obtain ⟨f,_,_,hf⟩ := framePairLiftExists F hX hY g V W s
    obtain ⟨l,hl,he'⟩ := C.change V U d
    intro x
    rw [hg W U _ _ (framePairLiftRefine F hX hY g V W s U d hf hl),hg W V s f hf,he']
    rfl
  have hi := framePairIndependent q hX hY g ((dmModulePullback g hX hY).obj M)
    (fun W => Γ((F.W along(W,g)).left, ⊤)) (fun {W U} d => (u U W d).left.appTop.hom)
    (fun W V s => (a W V s).toEquiv) hr hc
  have ex (W : FrameSchemeChart Y) (h : frameHasSectionPair hX hY g W) :
      ∃ V : FrameSchemeChart X, Nonempty ((sectionPairPresheaf g V.obj hX hY).obj (op W.obj)) := h
  choose V s using ex
  let t := fun W h => (s W h).some
  refine ⟨fun W h => a W (V W h) (t W h),fun W h => ha W _ _,?_,?_⟩
  · intro W h U r f hf x
    exact (hi W _ U (t W h) r _).trans (hg W U r f hf x)
  · intro W h U h' d f hf x
    have eq := frameTestArrowUnique hf (hu U W d)
    subst f
    exact (hi U _ (V W h) (t U h') ((sectionPairPresheaf g (V W h).obj hX hY).map d.op
      (t W h)) _).trans (hr W U d _ (t W h) x)

end HodgeAtoms
