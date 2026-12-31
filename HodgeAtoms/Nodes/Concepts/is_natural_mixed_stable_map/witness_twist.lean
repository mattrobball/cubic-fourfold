module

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

/-- Normalize a witness over a two-fibre product by modifying just its gluing. -/
theorem mixedWitnessTwist {S : Scheme.{0}} (G : Grp (Over S)) [IsCommMonObj G.X]
    [IsAffineHom G.X.hom] {X B : StackOver S}
    (q : StackOver.Hom X (quotientStackOver G.X (Over.mk (𝟙 S))))
    (p : StackOver.Hom B (quotientStackOver G.X (Over.mk (𝟙 S))))
    (R₀ : X.X.toSchPseudofunctor.CoGrothendieck ⥤
      (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck)
    (t : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck)
    (b : ∀ V : Scheme.{0}, B.X.toSchPseudofunctor.obj ⟨op V⟩ → (V ⟶ t.base.left))
    (hb : ∀ V y, B.str y = b V y ≫ t.base.hom) :
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let K := (quotientStackOver G.X (Over.mk (𝟙 S))).toOver.left.toSchPseudofunctor
    let σH : K.CoGrothendieck ⥤ H.CoGrothendieck := sliceExtensionTotalComparison H
    let D := TauCeti.Stack.twoFiberProduct.{1, 0} q.left p.left
    let c := Pseudofunctor.CoGrothendieck.map (fst.{1, 0} q.left p.left)
    let R := c ⋙ R₀
    let F := snd.{1, 0} q.left p.left ≫ p.left
    ∀ (ρ σ : R ⟶ (Functor.const _).obj t)
      (χ : (R ⋙ Pseudofunctor.CoGrothendieck.forget _) ⋙ Over.forget S ≅
        Pseudofunctor.CoGrothendieck.forget D),
      (∀ x, (totalProj H).IsHomLift (b x.base x.fiber.snd) (ρ.app x)) →
      (∀ x, (totalProj H).IsHomLift (b x.base x.fiber.snd) (σ.app x)) →
      (∀ x, ∃ h : (R.obj x).base.left = x.base, χ.hom.app x = eqToHom h) →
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
  intro H K σH D c R F ρ σ χ hρ hσ hχ htw
  let b' (x : D.CoGrothendieck) := b x.base x.fiber.snd
  have hF (x : D.CoGrothendieck) :
      SliceExtension.g ((F.app ⟨op x.base⟩).toFunctor.obj x.fiber) = b' x ≫ t.base.hom :=
    (p.str_app x.base x.fiber.snd).trans (hb _ _)
  obtain ⟨e, he⟩ := mixedWitnessMarkedTranslation G R t ρ σ χ F b' hF hρ hσ hχ
  obtain ⟨L, hL, hB, hl⟩ := exists_twoFiberProduct_twist q p e
  refine ⟨L, e, hL, hB, hl, ?_⟩
  intro x i hi
  let x' : D.CoGrothendieck := ⟨x.base, ⟨x.fiber.fst, x.fiber.snd, x.fiber.iso ≪≫ i⟩⟩
  obtain ⟨u, v, ha, hu, hv, hw⟩ := he x
  apply torsorTotalSpace_map_injective G
  · apply Over.OverMorphism.ext
    have h₁ := hρ x'
    have h₂ := hσ x
    change (totalProj H).map (ρ.app x') = (totalProj H).map (σ.app x)
    exact (IsHomLift.fac' (totalProj H) (b' x) (ρ.app x')).trans
      (IsHomLift.fac' (totalProj H) (b' x) (σ.app x)).symm
  · have ht := htw x i u v ha ((F.app ⟨op x.base⟩).toFunctor.obj x.fiber).2
    exact (ht ((congrArg (fun f => σH.map ((Pseudofunctor.CoGrothendieck.ι K x.base).map f))
      hi).trans hu) hv).trans hw

end HodgeAtoms.Stack
