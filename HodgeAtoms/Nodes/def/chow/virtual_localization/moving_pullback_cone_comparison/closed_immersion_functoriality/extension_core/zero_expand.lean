module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.bundle_basis
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartSection
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false in
/-- Across a retraction the same signed frame expresses the chart section
and every test section, with independently chosen test coefficients. -/
theorem coneSpecialization_zeroExpand {M : StackInGroupoids.{0}} (Q : StackFiniteLocallyFreeModule M)
    {x y z : M.toSchPseudofunctor.CoGrothendieck} [IsAffine y.base] [IsAffine z.base]
    {σ : Type} [Fintype σ] (b : Module.Basis σ Γ(z.base, ⊤) (Q.carrier.val.obj (op z)))
    (l : x ⟶ z) (m : z ⟶ x) (hm : m ≫ l = 𝟙 z) (f : y ⟶ z)
    (a : σ → Γ(x.base, ⊤)) (s : Q.carrier.val.obj (op y)) :
    let O := (ringCatSheaf (StackBigFlatSite.structureSheaf M.toSchPseudofunctor M.isGroupoid)).obj.obj
    ∃ (u : σ → Q.carrier.val.obj (op x)) (v : σ → Γ(y.base, ⊤)),
      -(∑ i, (show O (op x) from a i) • (show Q.carrier.val.obj (op x) from
        Q.carrier.val.map l.op (b i))) = ∑ i, (show O (op x) from a i) • u i ∧
      (∑ i, (show O (op y) from v i) • (show Q.carrier.val.obj (op y) from
        Q.carrier.val.map (f ≫ m).op (u i))) = s := by
  intro O
  obtain ⟨e,he⟩ := coneSpecialization_bundleBasis Q z (RingEquiv.refl _) b
  let φ := (totalSpaceHomEquiv (Q.pullback z) (Over.mk f.base)).symm
    ((Scheme.Modules.unitHomEquivTop
      ((Scheme.Modules.pullback f.base).obj (Q.pullback z).obj)).symm
      (((Q.pullbackIso z).hom.app (op (Over.mk f))).hom s))
  have hs := (bundleChartSection_eq_iff Q f φ s).mpr rfl
  have h := ((he f).2 φ).symm.trans hs
  refine ⟨fun i => -(Q.carrier.val.map l.op (b i)),
    fun i => φ.left.appTop (e (MvPolynomial.X i)), ?_, ?_⟩
  · simp only [smul_neg, Finset.sum_neg_distrib]
  · refine Eq.trans ?_ h
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_neg, smul_neg]
    have hh : Q.carrier.val.map (f ≫ m).op (Q.carrier.val.map l.op (b i)) =
        Q.carrier.val.map f.op (b i) := by
      rw [← Q.carrier.val.map_comp_apply, ← op_comp, Category.assoc, hm, Category.comp_id]
    rw [hh]
end HodgeAtoms.Stack
