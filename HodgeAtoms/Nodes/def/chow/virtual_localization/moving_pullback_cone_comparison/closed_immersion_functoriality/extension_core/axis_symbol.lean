module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.rees_values
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.axis_evaluation
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.normal_cone_section_value.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.section_value_at_cone_point.api
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped MonoidalCategory Classical
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

/-- Evaluating the negative class of a generator against its dual coordinate
gives the positive degree-one symbol in the marked cone chart. -/
theorem coneSpecialization_axisSymbol {X : StackInGroupoids.{0}}
    (L : StackFiniteLocallyFreeModule X)
    {x u : X.toSchPseudofunctor.CoGrothendieck} (n : x ⟶ u)
    {R : Type} [CommRing R] (j : u.base ⟶ Spec (.of R)) [AlgebraicGeometry.IsClosedImmersion j]
    (q : (L.pullback u).dual.obj ⟶ j.conormal.obj)
    (p : Over.mk n.base ⟶ Over.mk j.normalConeToBase)
    (φ : Over.mk n.base ⟶ (MorphismProperty.Over.forget _ _ u.base).obj
      ((totalSpaceScheme u.base).obj (L.pullback u)))
    (hφ : φ.left = p.left ≫ (normalConeToTotalSpace j (L.pullback u) q).left)
    {I : Type} [Fintype I] (b : I → L.carrier.val.obj (op u)) (r : I → Γ(x.base, ⊤))
    (hs : bundleChartSection L n φ =
      -(∑ i, r i • (show L.carrier.val.obj (op x) from L.carrier.val.map n.op (b i))))
    (i : I) (θ : Γ((L.pullback u).dual.obj, ⊤))
    (hd : ∀ l,
          let s := ((Scheme.Modules.pullbackId u.base).hom.app (L.pullback u).obj).app ⊤
            ((L.pullbackIso u).hom.app (op (Over.mk (𝟙 u))) (b l))
          (verticalEvaluation (L.pullback u) s).app ⊤ θ =
            if i = l then (1 : Γ(u.base, ⊤)) else 0)
    (p' : Over.mk j.normalConeToBase ⟶ Over.mk n.base) (hp : p' ≫ p = 𝟙 _)
    (J : Ideal R) (d : J.AssociatedGraded) (a : R) :
    let T := Spec (.of R)
    let O : T.AffineZariskiSite := ⟨⊤, isAffineOpen_top T⟩
    let K := j.ker.ideal O
    let sec := fun x : ↥(K ^ 1) => j.ker.sectionMk (x : Γ(T, ⊤))
      ((Scheme.IdealSheafData.sections_eq_ideal j.ker O).ge ((pow_one K).le x.property))
    ∀ (s : Γ(j.ker.sheaf, ⊤)) (_ : j.ker.sheafι.app ⊤ s = (Scheme.ΓSpecIso (.of R)).inv a)
      (_ : q.app ⊤ θ = -(Scheme.Modules.Hom.app j.conormalObjIsoPullbackKer.inv ⊤
        (j.pullbackSections j.ker.sheaf ⊤ s))),
      (∀ (x : ↥(K ^ 1)), p'.left.appTop (r i) =
          normalConeSectionValue j (Over.mk j.normalConeToBase) (𝟙 _)
            (Scheme.Modules.Hom.app j.conormalObjIsoPullbackKer.inv ⊤
              (j.pullbackSections j.ker.sheaf ⊤ (sec x))) →
          ∃ hx, d = Ideal.AssociatedGraded.mk J 1 ⟨(Scheme.ΓSpecIso (.of R)).hom x, hx⟩) →
      ∃ ha, d = Ideal.AssociatedGraded.mk J 1 ⟨a, ha⟩ := by
  intro T O K sec s hsec hq symb
  have ev := coneSpecialization_axisEvaluation L n j q p φ hφ b r hs i θ hd
  have hx : j.ker.sheafι.app ⊤ s ∈ K := by
    exact (Scheme.IdealSheafData.sections_eq_ideal j.ker O).le (j.ker.sheafι_app_mem ⊤ s)
  let y : ↥(K ^ 1) := ⟨_, (pow_one K).ge hx⟩
  have hy : sec y = s := by
    exact j.ker.sectionMk_sheafι_app s
  have eq : (Scheme.ΓSpecIso (.of R)).hom y = a := by
    change (Scheme.ΓSpecIso (.of R)).hom (j.ker.sheafι.app ⊤ s) = a
    rw [hsec, Iso.inv_hom_id_apply]
  rw [← eq]
  apply symb y
  rw [hy, ev, hq, map_neg, ← normalConeSectionValue_comp, hp,
    normalConeSectionValue_def, conePointSectionValue_eq, map_neg, map_neg]
  rw [neg_neg, normalConeSectionValue_def, conePointSectionValue_eq]

end HodgeAtoms.Stack
