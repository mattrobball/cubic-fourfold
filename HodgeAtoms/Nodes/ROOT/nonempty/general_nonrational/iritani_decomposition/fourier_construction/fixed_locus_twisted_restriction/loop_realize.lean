module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_translates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_carry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_inclusion
public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections

set_option quotPrecheck false
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "ap(" f "," S ")" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op S⟩)
local notation "ob(" A "," S ")" => (St A).obj ⟨op S⟩
local notation "S₀" => Spec (CommRingCat.of ℂ)

open CategoryTheory.Pseudofunctor (CoGrothendieck)
local notation "cm(" x ")" => CoGrothendieck.map x
local notation "tot" => HodgeAtoms.markedCurveTotalMap

local notation "gen(" g "," Q "," r ")" => (fun (V : Scheme.{0}) t =>
  (ap(g,V)).obj (((St Q).map (Quiver.Hom.op t).toLoc).toFunctor.obj r))

/-- The pointed symmetries of the stable family give a normalized loop with both
the prescribed translations and the prescribed section scalars. -/
theorem bigJFixed_loop_realize {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {P : PrestableTheory Y n β} (μ : P.CurveModel)
    (T : Grp (Over S₀)) [ModObj T.X Y.over] {W Q : StackInGroupoids.{0}}
    (τ : St W ⟶ St (stableMapDMRealization Y n β).X) (w : St Q ⟶ St W)
    (t : St W ⟶ St (schemeStack T.X.left))
    {hG : IsGroupoidValued (markedCurveStack.{0} n)}
    {hS : (markedCurveStack.{0} n).IsStack Scheme.fppfTopology}
    (N : StackFiniteLocallyFreeModule ⟨markedCurveStack n,hG,hS⟩)
    (r : ∀ z : CoGrothendieck (St W), Γ(z.base,⊤)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let J := cm(τ) ⋙ sliceExtensionTotalComparison (degreeStableMapProperty Y n β).fullsubcategory
    let F := fun z => (J.obj z).fiber.obj.of.obj
    ∀ (E : ∀ z, (F z).curve ≅ (F z).curve),
    (∀ z, (E (cm(w).obj z)).hom.hom = 𝟙 _) →
    (∀ {z u} (f : z ⟶ u), (E z).hom.hom ≫
      markedMapTotalCurveMap (degreeStableMapProperty Y n β) (J.map f) =
      markedMapTotalCurveMap (degreeStableMapProperty Y n β) (J.map f) ≫ (E u).hom.hom) →
    (∀ z, ∃ (g : (J.obj z).base ⟶ T.X) (e : (J.obj z).base.left = z.base)
      (s : Γ((J.obj z).base.left,⊤)),
      (∀ V (k : V ⟶ z.base), ((ap(t,V)).obj (((St W).map k.op.toLoc).toFunctor.obj z.fiber)).down.as = k ≫ eqToHom e.symm ≫ g.left) ∧
      (E z).hom.hom ≫ (F z).map = (F z).map ≫
        ((TargetPresheafAction.ofModObj T Y.over).act (J.obj z).base g⁻¹).hom ∧
      BigJFixedLoopWitness N (F z).curve (E z).hom.hom s ∧
      (eqToHom e.symm).appTop.hom s = r z) →
    ∃ η : τ ≫ P.p ≅ τ ≫ P.p, Bicategory.whiskerLeftIso w η = Iso.refl _ ∧
      (∀ V (x : ob(W,V)), bigJFixed_prefix_translates (Y := Y) (schemeTargetAction T Y.over).choose
        gen(t,W,x) (μ.family ((ap(τ ≫ P.p,V)).obj x)).space.hom.hom
        (μ.domainValue ((ap(τ,V)).obj x) (𝟙 _))
        (μ.domainValue ((ap(τ,V)).obj x) ((η.inv.as.app ⟨op V⟩).toNatTrans.app x))) ∧
      ∀ V (x : ob(W,V)), BigJFixedLoopScalar (τ ≫ P.p) η μ.b N V x (r ⟨V,x⟩) := by
  let := degreeStableMapProperty_isClosed Y n β
  intro J F E hw hn ht
  let Z := cm(τ) ⋙ stableMapCurve Y n β
  have hmap {x y} (f : x ⟶ y) : Z.map f =
      markedMapTotalCurveMap (degreeStableMapProperty Y n β) (J.map f) :=
    bigJFixed_loop_inclusion _ _
  let L : Z ≅ Z := NatIso.ofComponents (fun z =>
    ⟨(E z).hom.hom,(E z).inv.hom,congrArg PointedPrestableFamily.Hom.hom (E z).hom_inv_id,
      congrArg PointedPrestableFamily.Hom.hom (E z).inv_hom_id⟩)
    (fun {x y} f => by rw [hmap]; exact (hn f).symm)
  obtain ⟨η,hη,he⟩ := bigJFixed_loop_total μ τ w L (fun z => by
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ eqToHom (stableMapFamily_base (cm(τ).obj z)))
      (E z).hom.hom_comp_toBase)) (fun z j => by
    exact (Category.assoc _ _ _).trans (congrArg (eqToHom (stableMapFamily_base (cm(τ).obj z)).symm ≫ ·)
      ((E z).hom.marking_comp_hom j))) hw
  refine ⟨η,hη,fun V x => ?_,fun V x => ?_⟩
  · obtain ⟨g,e,s,hg,hf,_⟩ := ht ⟨V,x⟩
    exact bigJFixed_loop_translates μ T _ _ _ g _ hg (he V x) hf
  · let z : CoGrothendieck (St W) := ⟨V,x⟩
    obtain ⟨g,e,s,_,_,hs,hr⟩ := ht z
    rw [← hr]
    apply (BigJFixedLoopScalar_iff ..).mpr
    exact bigJFixed_loop_carry N (F z).curve _ s hs _ e _ rfl (μ.total (cm(τ).obj z))
      (μ.total_base _) (μ.total_mark _) (he V x)
end HodgeAtoms.Stack
