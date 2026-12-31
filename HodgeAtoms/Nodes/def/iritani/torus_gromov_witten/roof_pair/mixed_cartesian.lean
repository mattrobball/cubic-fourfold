module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.preimage
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.stable_base
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.transport
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.principal_cartesian
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_full_faithful
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.torus_cover
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_projection

public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.family_preimage
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.transport_hom

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms stableMapObjectProperty_isClosed
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GT(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))

/-- Transport of natural mixed stable maps along a cartesian change
of target is itself cartesian over the two bases. -/
theorem naturalMixedStableMap_cartesian
    (X : SmoothProjectiveComplexVariety) (G H : Grp (Over S))
    [ModObj G.X X.over] [ModObj H.X X.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over))
    (hG : IsSplitTorusOver G) (hH : IsSplitTorusOver H)
    {m r : ℕ} (σ : GT(m) ⟶ G) (ρ : GT(r) ⟶ H) (hr : r = 1 ∨ r = 2)
    {v d v' d' : ℤ} (a : EdidinGrahamStablePair (K := ℂ) m v d)
    (b : EdidinGrahamStablePair (K := ℂ) r v' d')
    (Y : Over a.pair.quotient.left) (Z : Over b.pair.quotient.left)
    (c : a.pair.torsorObject.E ⊗ X.over ⟶ (Over.map a.pair.quotient.hom).obj Y)
    (c' : b.pair.torsorObject.E ⊗ X.over ⟶ (Over.map b.pair.quotient.hom).obj Z)
    {K : Over S} {actU : K ⊗ a.pair.torsorObject.E ⟶ a.pair.torsorObject.E}
    {actX : K ⊗ X.over ⟶ X.over}
    (hassoc : IsAlgebraicAssociatedBundle actU actX a.pair.torsorObject.π Y c)
    (hsqA : IsPullback c.left (fst a.pair.torsorObject.E X.over).left Y.hom a.pair.torsorObject.π.left)
    (hsq : IsPullback c'.left (fst b.pair.torsorObject.E X.over).left Z.hom b.pair.torsorObject.π.left)
    (l : a.pair.torsorObject.E ⟶ b.pair.torsorObject.E) (u : Y.left ⟶ Z.left)
    (b₀ : a.pair.quotient.left ⟶ b.pair.quotient.left)
    (hu : IsPullback u Y.hom Z.hom b₀)
    (hl : l.left ≫ b.pair.torsorObject.π.left = a.pair.torsorObject.π.left ≫ b₀)
    (hm : m = 1 ∨ m = 2)
    (hc : c.left ≫ u = (l ▷ X.over).left ≫ c'.left) :
    let M := stableMapEquivariantChowStack X G hG n β σ
    let N := stableMapEquivariantChowStack X H hH n β ρ
    let p := stackActionQuotientForget GT(m) M.stack M.action
    let q := stackActionQuotientForget GT(r) N.stack N.action
    let A := (a.mixed p).X.toSchPseudofunctor
    let B := (b.mixed q).X.toSchPseudofunctor
    let D := sliceExtension (stableMapSlicePseudofunctor Y.hom n)
    let E := sliceExtension (stableMapSlicePseudofunctor Z.hom n)
    ∀ (_ : IsSeparatedDMFiniteType (a.mixed p)) (_ : IsSeparatedDMFiniteType (b.mixed q))
      (Φ : A ⟶ D) (Ψ : B ⟶ E)
      (_ : Nonempty ((Φ ≫ sliceToBase (stableMapSlicePseudofunctor Y.hom n)) ≅
        (StackOver.twoFibreProductSnd p a.classifying).left))
      (_ : Nonempty ((Ψ ≫ sliceToBase (stableMapSlicePseudofunctor Z.hom n)) ≅
        (StackOver.twoFibreProductSnd q b.classifying).left))
      (_ : IsNaturalMixedStableMap X G hG σ n β a Y c Φ)
      (_ : IsNaturalMixedStableMap X H hH ρ n β b Z c' Ψ)
      (α : D ⟶ E)
      (_ : (α ≫ sliceToBase (stableMapSlicePseudofunctor Z.hom n)) ≅
        sliceToBase (stableMapSlicePseudofunctor Y.hom n) ≫ schemeStackMap b₀),
      let T := sliceExtensionTotalComparison (stableMapSlicePseudofunctor Y.hom n)
      let L := CoGrothendieck.map α ⋙ sliceExtensionTotalComparison (stableMapSlicePseudofunctor Z.hom n)
      ∀ r : L ⋙ CoGrothendieck.forget (stableMapSlicePseudofunctor Z.hom n) ≅ T ⋙ CoGrothendieck.forget (stableMapSlicePseudofunctor Y.hom n) ⋙ Over.map b₀,
      (∀ x, (r.hom.app x).left ≫ (sliceExtensionTotalComparisonProjection (stableMapSlicePseudofunctor Y.hom n)).hom.app x =
        (sliceExtensionTotalComparisonProjection (stableMapSlicePseudofunctor Z.hom n)).hom.app ((CoGrothendieck.map α).obj x)) →
      ∀ e : ∀ x, (L.obj x).fiber.obj.of.obj.curve.total ≅ (T.obj x).fiber.obj.of.obj.curve.total,
      (∀ {x y} (f : x ⟶ y), markedMapTotalCurveMap (stableMapObjectProperty Z.hom n) (L.map f) ≫ (e y).hom =
        (e x).hom ≫ markedMapTotalCurveMap (stableMapObjectProperty Y.hom n) (T.map f)) →
      (∀ x, (e x).hom ≫ (T.obj x).fiber.obj.of.obj.curve.toBase =
          (L.obj x).fiber.obj.of.obj.curve.toBase ≫ (r.hom.app x).left ∧
        (∀ a, (L.obj x).fiber.obj.of.obj.curve.marking a ≫ (e x).hom =
          (r.hom.app x).left ≫ (T.obj x).fiber.obj.of.obj.curve.marking a) ∧
        (L.obj x).fiber.obj.of.obj.map ≫ pullback.fst Z.hom (L.obj x).base.hom =
          (e x).hom ≫ (T.obj x).fiber.obj.of.obj.map ≫ pullback.fst Y.hom (T.obj x).base.hom ≫ u) →
      let P := (StackOver.twoFibreProductSnd p a.classifying).left
      let Q := (StackOver.twoFibreProductSnd q b.classifying).left
      ∃ f : A ⟶ B, Nonempty (f ≫ Ψ ≅ Φ ≫ α) ∧
        ∃ e : f ≫ Q ≅ P ≫ schemeStackMap b₀,
          IsTwoCartesianWithCell Q (schemeStackMap b₀) f P e := by
  intro M N p q A B D E hA hB Φ Ψ ha hb hΦ hΨ α hbase T L R hR e he hk P Q
  have hα := stableMapStrongBaseChange_pointwise Y.hom b₀ Z.hom u n α R hR e hk
  obtain ⟨f,⟨i⟩⟩ := naturalMixedStableMap_transport X G H n β hG hH σ ρ hr a b Y Z c c'
    hsq l u hc hB Φ Ψ hb hΦ hΨ α hα
  have ff := naturalMixedStableMap_fullFaithful X G n β hG σ hm a Y c hsqA hA Φ ha hΦ
  have gg := naturalMixedStableMap_fullFaithful X H n β hH ρ hr b Z c' hsq hB Ψ hb hΨ
  obtain ⟨ia⟩ := ha
  obtain ⟨ib⟩ := hb
  let cell : f ≫ Q ≅ P ≫ schemeStackMap b₀ :=
    Bicategory.whiskerLeftIso f ib.symm ≪≫ (Bicategory.associator _ _ _).symm ≪≫
    Bicategory.whiskerRightIso i _ ≪≫ (Bicategory.associator _ _ _) ≪≫ Bicategory.whiskerLeftIso Φ hbase ≪≫
    (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso ia _
  have := a.pair.torsorObject.isTorsor.isFlat
  have := a.pair.torsorObject.isTorsor.isSurjective
  have := a.pair.torsorObject.isTorsor.locallyOfFinitePresentation
  refine ⟨f,⟨i⟩,cell,isTwoCartesian_of_principalCover (M := (a.mixed p).X) (N := (b.mixed q).X)
    a.pair.torsorObject.π.left f P Q b₀ cell ?_ ?_⟩
  · have compare {C D E F : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} E] [Category.{0} F]
        (a : C ⥤ D) (p : C ⥤ E) (q : D ⥤ F) (g : E ⥤ F)
        [p.Full] [p.Faithful] [q.Full] [q.Faithful] (j : a ⋙ q ≅ p ⋙ g)
        (x y : C) (h : Function.Bijective (fun m : p.obj x ⟶ p.obj y => g.map m)) :
        Function.Bijective (fun m : x ⟶ y => a.map m) := by
      constructor
      · intro m n hmn
        apply p.map_injective
        apply h.1
        apply (cancel_epi (j.hom.app x)).mp
        exact (j.hom.naturality m).symm.trans
          ((congrArg (fun v => q.map v ≫ j.hom.app y) hmn).trans (j.hom.naturality n))
      · intro m
        obtain ⟨k,hk⟩ := h.2 (j.inv.app x ≫ q.map m ≫ j.hom.app y)
        refine ⟨p.preimage k,q.map_injective ?_⟩
        apply (cancel_mono (j.hom.app y)).mp
        refine (j.hom.naturality _).trans ?_
        change j.hom.app x ≫ g.map (p.map (p.preimage k)) = _
        rw [p.map_preimage,show g.map k = _ from hk, Iso.hom_inv_id_app_assoc]
    intro V x y w hx hy
    obtain ⟨hfull,hfaith⟩ := ff V
    obtain ⟨gfull,gfaith⟩ := gg V
    refine compare (f.app ⟨op V⟩).toFunctor (Φ.app ⟨op V⟩).toFunctor
      (Ψ.app ⟨op V⟩).toFunctor (α.app ⟨op V⟩).toFunctor
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp i ⟨op V⟩)) x y
      (stableMapTransport_hom Y.hom b₀ Z.hom u hu n α R hR e he hk V _ _ ?_)
    have hxy : (P.app ⟨op V⟩).toFunctor.obj x = (P.app ⟨op V⟩).toFunctor.obj y :=
      by apply ULift.ext; apply Discrete.ext; exact hx.trans hy.symm
    let j := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ia ⟨op V⟩)
    apply ULift.ext
    have hj := j.hom.app x ≫ eqToHom hxy ≫ j.inv.app y
    apply Discrete.ext
    exact Discrete.eq_of_hom (X := (((Φ ≫ sliceToBase (stableMapSlicePseudofunctor Y.hom n)).app ⟨op V⟩).toFunctor.obj x).down)
      (Y := (((Φ ≫ sliceToBase (stableMapSlicePseudofunctor Y.hom n)).app ⟨op V⟩).toFunctor.obj y).down) hj
  · intro V y w hy
    have hw : y.snd.down.as = (w ≫ l.left) ≫ b.pair.torsorObject.π.left := by
      rw [Category.assoc, hl]
      exact hy
    obtain ⟨t,ht,hd,k,hk',hn,j,ju,jx,jy⟩ :=
      naturalMixedStableMap_chart X H n β hH ρ b Z c' Ψ hΨ V y (w ≫ l.left) hw
    obtain ⟨z,⟨iz⟩,k',hk'',hn',j',ju',jx',jy'⟩ :=
      mixedFamilyTransport_preimage X n a b Y Z c c' hassoc hsq l u hc α hα V w _ t ht
        k hk' hn j ju jx jy
    obtain ⟨x,hx,⟨ix⟩⟩ := naturalMixedStableMap_chart_preimage X G n β hG σ hm a Y c hsqA
      hA Φ hΦ V w z t ht hd k' hk'' hn' j' ju' jx' jy'
    obtain ⟨gfull,gfaith⟩ := gg V
    let jv := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp i ⟨op V⟩)
    exact ⟨x,hx,⟨(Ψ.app ⟨op V⟩).toFunctor.preimageIso
      (jv.app x ≪≫ (α.app ⟨op V⟩).toFunctor.mapIso ix ≪≫ iz)⟩⟩

end HodgeAtoms
