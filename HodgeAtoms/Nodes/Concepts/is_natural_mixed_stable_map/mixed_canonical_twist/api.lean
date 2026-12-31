module

import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.canonical_transport
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.quotient_vertical
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.mixed_canonical_twist
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.torsor_translation_twist
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.mixed_torsor_canonical_map
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.mixed_torsor_canonical_map_lift
import HodgeAtoms.Nodes.«def».stack_layer.equivariant_unit_functor
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_forget.presentation_forget_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local irreducible] stackActionQuotientSlicePresentation
set_option cleanup.letToHave false

/-- Twisting the gluing isomorphism of a mixed-quotient object by a vertical translation translates
the total-space map of `mixedCanonicalTorsorMap` by the corresponding section of the torus. -/
theorem mixedCanonicalTorsorMap_app_gluing_twist {k : Type} [Field k] {r : ℕ} {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d)
    (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (A : CoherentGroupPresheafAction
      (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F.val)
    :
    let G := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let H := quotientSlice G.X (Over.mk (𝟙 (Spec (CommRingCat.of k))))
    let q := stackActionQuotientForget G F A
    let P := stackActionQuotientSlicePresentation G F A
    let c := Pseudofunctor.CoGrothendieck.map
      (TauCeti.Stack.twoFiberProduct.fst.{1, 0} q.left a.classifying.left)
    let σF := sliceExtensionTotalComparison P.1
    let E := P.2.val.functor ⋙ Pseudofunctor.CoGrothendieck.forget _
    let t : H.CoGrothendieck := ⟨a.pair.quotient, a.pair.torsorObject⟩
    let ρ : (c ⋙ σF ⋙ P.2.val.functor) ⋙ Pseudofunctor.CoGrothendieck.forget _ ⟶
        (Functor.const _).obj t := mixedCanonicalTorsorMap a F A
    let K := (quotientStackOver (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))).X
      (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toOver.left.toSchPseudofunctor
    let σH : K.CoGrothendieck ⥤ H.CoGrothendieck := sliceExtensionTotalComparison H
    let cSnd := Pseudofunctor.CoGrothendieck.map
      (TauCeti.Stack.twoFiberProduct.snd.{1, 0} q.left a.classifying.left)
    ∀ (x : (TauCeti.Stack.twoFiberProduct.{1, 0} q.left a.classifying.left).CoGrothendieck)
      (e : ((a.classifying.left.app ⟨op x.base⟩).toFunctor.obj x.fiber.snd) ≅
        ((a.classifying.left.app ⟨op x.base⟩).toFunctor.obj x.fiber.snd)),
    let x' : (TauCeti.Stack.twoFiberProduct.{1, 0} q.left a.classifying.left).CoGrothendieck :=
      ⟨x.base, ⟨x.fiber.fst, x.fiber.snd, x.fiber.iso ≪≫ e⟩⟩
    let src := E.obj (σF.obj (c.obj x))
    let bTot : H.CoGrothendieck :=
      σH.obj ((Pseudofunctor.CoGrothendieck.map a.classifying.left).obj (cSnd.obj x))
    let φ := σH.map ((Pseudofunctor.CoGrothendieck.ι K x.base).map e.hom)
    letI := t.fiber.act
    ∀ (u : bTot.base ⟶ G.X) (uR : src.base ⟶ G.X)
      (ha : src.base.left = x.base) (hd : bTot.base.left = x.base),
      φ = (Pseudofunctor.CoGrothendieck.ι H bTot.base).map
        (torsorTranslationIso G bTot.fiber u).hom →
      eqToHom ha.symm ≫ uR.left = eqToHom hd.symm ≫ u.left →
      ((torsorTotalSpace G).map (ρ.app x')).hom =
        (src.fiber.π ≫ uR) •
          (show src.fiber.E ⟶ t.fiber.E from
            ((torsorTotalSpace G).map (ρ.app x)).hom) := by

  intro G H q P c σF E t ρ K σH cSnd x e
  refine fun u uR ha hd => ?_
  let y : (sliceExtension P.1).CoGrothendieck := c.obj x
  have h := mixedCanonicalComparisonLifts (r := r) F A y
  have h3 := quotientStackOver_vertical_lift G.X (Over.mk (𝟙 (Spec (CommRingCat.of k))))
  have hcomp := canonicalTorsorTranslation_of_comparison G
    (K := K) (D₁ := P.1.CoGrothendieck) (T_tot := StackActionQuotientTotal G A)
    q.left a.classifying.left σF σH
    (Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceForget G F A))
    (stackActionQuotientForgetComparison (r := r) F A).inv
    P.2.val.functor (Pseudofunctor.CoGrothendieck.forget _)
    (stackActionQuotientSlicePresentationForgetIso G F A).inv
    t (classifyingToPairTorsor a) ρ (mixedCanonicalTorsorMap_eq a F A) h3 x e
  have rearrange {A₁ A₂ A₃ A₄ B : Prop} (h : A₁ → A₂ → A₃ → A₄ → B)
      (p : A₃) (q : A₄) : A₁ → A₂ → B := fun a b => h a b p q
  have hr := rearrange (hcomp u uR ha hd)
  have hr1 := hr h.1
  have hr2 := hr1 h.2
  dsimp only [cSnd, E, c, H, K, G] at hr2 ⊢
  with_reducible exact hr2

end HodgeAtoms.Stack
