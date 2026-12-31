module

public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.witness_twist
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.mixed_canonical_twist.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.mixed_torsor_canonical_map_lift
import HodgeAtoms.Nodes.Concepts.action_quotient_underlying_test_marking

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.quotient_stack_over
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.twist
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.witness_marked
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_map.api
import HodgeAtoms.Nodes.«def».stack_layer.equivariant_unit_functor

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option cleanup.letToHave false

open TauCeti.Stack.twoFiberProduct

attribute [local irreducible] stackActionQuotientSlicePresentation

private theorem mixedWitnessTwistOfMarking {S : Scheme.{0}} (G : Grp (Over S)) [IsCommMonObj G.X]
    [IsAffineHom G.X.hom] {X B : StackOver S}
    (q : StackOver.Hom X (quotientStackOver G.X (Over.mk (𝟙 S))))
    (p : StackOver.Hom B (quotientStackOver G.X (Over.mk (𝟙 S))))
    {D₁ T_tot : Type*} [Category* D₁] [Category* T_tot]
    (σF : X.X.toSchPseudofunctor.CoGrothendieck ⥤ D₁)
    (E_P : D₁ ⥤ T_tot)
    (U_tot : T_tot ⥤
      (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck)
    (t : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck)
    (b : ∀ V : Scheme.{0}, B.X.toSchPseudofunctor.obj ⟨op V⟩ → (V ⟶ t.base.left))
    (hb : ∀ V y, B.str y = b V y ≫ t.base.hom) :
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let K := (quotientStackOver G.X (Over.mk (𝟙 S))).toOver.left.toSchPseudofunctor
    let σH : K.CoGrothendieck ⥤ H.CoGrothendieck := sliceExtensionTotalComparison H
    let D := TauCeti.Stack.twoFiberProduct.{1, 0} q.left p.left
    let c := Pseudofunctor.CoGrothendieck.map (fst.{1, 0} q.left p.left)
    let R₀ := σF ⋙ E_P ⋙ U_tot
    let R := (c ⋙ σF ⋙ E_P) ⋙ U_tot
    let F := snd.{1, 0} q.left p.left ≫ p.left
    ∀ (ρ σ : R ⟶ (Functor.const _).obj t)
      (h : ∀ x, (R₀.obj x).base.left = x.base)
      (_χ : {i : R₀ ⋙ totalProj H ≅ Pseudofunctor.CoGrothendieck.forget X.X.toSchPseudofunctor //
        ∀ x, i.hom.app x = eqToHom (h x)}),
      (∀ x, (totalProj H).IsHomLift (b x.base x.fiber.snd) (ρ.app x)) →
      (∀ x, (totalProj H).IsHomLift (b x.base x.fiber.snd) (σ.app x)) →
      (∀ (x : D.CoGrothendieck)
        (i : ((p.left.app ⟨op x.base⟩).toFunctor.obj x.fiber.snd) ≅
          ((p.left.app ⟨op x.base⟩).toFunctor.obj x.fiber.snd)),
        let x' : D.CoGrothendieck :=
          ⟨x.base, ⟨x.fiber.fst, x.fiber.snd, x.fiber.iso ≪≫ i⟩⟩
        let a := (F.app ⟨op x.base⟩).toFunctor.obj x.fiber
        letI := t.fiber.act
        ∀ (u : a.1.base ⟶ G.X) (v : (R.obj x).base ⟶ G.X)
          (ha : (R.obj x).base.left = x.base) (hd : a.1.base.left = x.base),
          σH.map ((Pseudofunctor.CoGrothendieck.ι K x.base).map i.hom) =
            (Pseudofunctor.CoGrothendieck.ι H a.1.base).map (torsorTranslationIso G a.1.fiber u).hom →
          eqToHom ha.symm ≫ v.left = eqToHom hd.symm ≫ u.left →
          ((torsorTotalSpace G).map (ρ.app x')).hom =
            ((R.obj x).fiber.π ≫ v) • (show (R.obj x).fiber.E ⟶ t.fiber.E from
              ((torsorTotalSpace G).map (ρ.app x)).hom)) →
      ∃ (L : StackOver.Hom (StackOver.twoFibreProduct q p) (StackOver.twoFibreProduct q p))
        (e : F ≅ F),
        L.left.vcomp (StackOver.twoFibreProductFst q p).left =
          (StackOver.twoFibreProductFst q p).left ∧
        L.left.vcomp (StackOver.twoFibreProductSnd q p).left =
          (StackOver.twoFibreProductSnd q p).left ∧
        L.left = lift.{1, 0} q.left p.left (fst.{1, 0} q.left p.left) (snd.{1, 0} q.left p.left)
          (iso.{1, 0} q.left p.left ≪≫ e) ∧
        ∀ (x : D.CoGrothendieck) (i : ((F.app ⟨op x.base⟩).toFunctor.obj x.fiber) ≅
          ((F.app ⟨op x.base⟩).toFunctor.obj x.fiber)),
          i.hom = (e.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber →
          ρ.app ⟨x.base, ⟨x.fiber.fst, x.fiber.snd, x.fiber.iso ≪≫ i⟩⟩ = σ.app x := by
  intro H K σH D c R₀ R F ρ σ h χ hρ hσ htw
  exact mixedWitnessTwist G q p R₀ t b hb ρ σ (Functor.isoWhiskerLeft c χ.val) hρ hσ
    (fun x => ⟨h (c.obj x), χ.property (c.obj x)⟩) htw

/-- Normalize a mixed quotient witness by twisting only the gluing. -/
theorem mixedCanonicalWitnessTwist {k : Type} [Field k] {r : ℕ} {v d : ℤ}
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
    let E := P.2.val.functor
    let t : H.CoGrothendieck := ⟨a.pair.quotient, a.pair.torsorObject⟩
    let ρ : (c ⋙ σF ⋙ E) ⋙ Pseudofunctor.CoGrothendieck.forget _ ⟶
        (Functor.const _).obj t := mixedCanonicalTorsorMap a F A
    let p := a.classifying
    let D := TauCeti.Stack.twoFiberProduct.{1, 0} q.left p.left
    let J := snd.{1, 0} q.left p.left ≫ p.left
    ∀ (σ : (c ⋙ σF ⋙ E) ⋙ Pseudofunctor.CoGrothendieck.forget _ ⟶
        (Functor.const _).obj t),
      (∀ x, (totalProj H).IsHomLift
        (show x.base ⟶ a.pair.quotient.left from x.fiber.snd.down.as) (σ.app x)) →
      ∃ (L : StackOver.Hom (StackOver.twoFibreProduct q p) (StackOver.twoFibreProduct q p))
        (e : J ≅ J),
        L.left.vcomp (StackOver.twoFibreProductFst q p).left =
          (StackOver.twoFibreProductFst q p).left ∧
        L.left.vcomp (StackOver.twoFibreProductSnd q p).left =
          (StackOver.twoFibreProductSnd q p).left ∧
        L.left = lift.{1, 0} q.left p.left (fst.{1, 0} q.left p.left) (snd.{1, 0} q.left p.left)
          (iso.{1, 0} q.left p.left ≪≫ e) ∧
        ∀ (x : D.CoGrothendieck) (i : ((J.app ⟨op x.base⟩).toFunctor.obj x.fiber) ≅
          ((J.app ⟨op x.base⟩).toFunctor.obj x.fiber)),
          i.hom = (e.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber →
          ρ.app ⟨x.base, ⟨x.fiber.fst, x.fiber.snd, x.fiber.iso ≪≫ i⟩⟩ = σ.app x := by
  refine fun σ hσ => ?_
  let G := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
  let P := stackActionQuotientSlicePresentation G F A
  let σF := sliceExtensionTotalComparison P.1
  exact mixedWitnessTwistOfMarking G (stackActionQuotientForget G F A) a.classifying
    (D₁ := P.1.CoGrothendieck) (T_tot := StackActionQuotientTotal G A)
    σF P.2.val.functor (Pseudofunctor.CoGrothendieck.forget _)
    ⟨a.pair.quotient, a.pair.torsorObject⟩ (fun _ y => y.down.as)
    (fun _ _ => rfl)
    (mixedCanonicalTorsorMap a F A) σ
    (fun x => (congrArg Over.left (Functor.congr_obj P.2.property (σF.obj x))).trans x.fiber.2)
    (actionQuotientUnderlyingTestMarking G F A)
    (mixedCanonicalTorsorMap_isHomLift a F A) hσ (mixedCanonicalTorsorMap_app_gluing_twist a F A)

end HodgeAtoms.Stack
