module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.theta_identity_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_cocycle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.wedge_data
public import StacksFrontier.AlgebraicGeometry.ProjectiveBundleConormal.SectionsClause

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace HodgeAtoms

local notation "Line[" A "]" =>
  localDeterminantLine (LCICurveChart.p A) (LCICurveChart.i A) (LCICurveChart.d A)
    (LCICurveChart.smooth A) (LCICurveChart.positive A)
    (LCICurveChart.regular A) (LCICurveChart.conormalRank A)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- If the normalized chart comparison satisfies the expected square for the
identity charts of two smooth charts, then it satisfies the square for the
two charts themselves. -/
@[blueprint "HodgeAtoms.chart_square_of_identity_chart_square"]
theorem chart_square_of_identity_chart_square
    {S C : Scheme.{u}} (f : C ⟶ S) [TauCeti.AlgebraicGeometry.PrestableFamily f]
    (A B : LCICurveChart f)
    (hA : ∀ x : A.W, A.e x ∈ f.smoothLocus)
    (hB : ∀ x : B.W, B.e x ∈ f.smoothLocus)
    (r : B.W ⟶ A.W) [Etale r] (hr : r ≫ A.e = B.e)
    (hid : let IA := smooth_identity_chart A (smoothChart_structural_smooth f A hA)
           let IB := smooth_identity_chart B (smoothChart_structural_smooth f B hB)
           let θ := (local_orientation_comparison_exists f IA IB r hr).exists.choose
           let δ := (schemeDifferentialPair_etaleComparison (IA.e ≫ f) (IB.e ≫ f) r (𝟙 S)
             (by rw [← Category.assoc, hr, Category.comp_id])).exists.choose
           θ.hom ≫ (Classical.choose (smoothChart_wedge_data f IB hB)).hom =
             (Scheme.Modules.pullback r).map
               (Classical.choose (smoothChart_wedge_data f IA hA)).hom ≫ δ.hom) :
    let θ := (local_orientation_comparison_exists f A B r hr).exists.choose
    let δ := (schemeDifferentialPair_etaleComparison (A.e ≫ f) (B.e ≫ f) r (𝟙 S)
      (by rw [← Category.assoc, hr, Category.comp_id])).exists.choose
    θ.hom ≫ (Classical.choose (smoothChart_wedge_data f B hB)).hom =
      (Scheme.Modules.pullback r).map
        (Classical.choose (smoothChart_wedge_data f A hA)).hom ≫ δ.hom := by
  classical
  intro θAB δAB
  let IA := smooth_identity_chart A (smoothChart_structural_smooth f A hA)
  let IB := smooth_identity_chart B (smoothChart_structural_smooth f B hB)
  let σA : Line[A] ≅ (schemeDifferentialPair (A.e ≫ f)).1 :=
    Classical.choose (smoothChart_wedge_data f A hA)
  let σB : Line[B] ≅ (schemeDifferentialPair (B.e ≫ f)).1 :=
    Classical.choose (smoothChart_wedge_data f B hB)
  let σIA : Line[IA] ≅ (schemeDifferentialPair (IA.e ≫ f)).1 :=
    Classical.choose (smoothChart_wedge_data f IA hA)
  let σIB : Line[IB] ≅ (schemeDifferentialPair (IB.e ≫ f)).1 :=
    Classical.choose (smoothChart_wedge_data f IB hB)
  let θAIA : (Scheme.Modules.pullback (𝟙 A.W)).obj Line[A] ≅ Line[IA] :=
    (local_orientation_comparison_exists f A IA (𝟙 A.W) (Category.id_comp A.e)).exists.choose
  let θBIB : (Scheme.Modules.pullback (𝟙 B.W)).obj Line[B] ≅ Line[IB] :=
    (local_orientation_comparison_exists f B IB (𝟙 B.W) (Category.id_comp B.e)).exists.choose
  let θIAIB : (Scheme.Modules.pullback r).obj Line[IA] ≅ Line[IB] :=
    (local_orientation_comparison_exists f IA IB r hr).exists.choose
  let θAIB : (Scheme.Modules.pullback r).obj Line[A] ≅ Line[IB] :=
    (local_orientation_comparison_exists f A IB r hr).exists.choose
  let pA : (Scheme.Modules.pullback (𝟙 A.W)).obj Line[A] ≅ Line[A] :=
    (Scheme.Modules.pullbackId A.W).app Line[A]
  let pB : (Scheme.Modules.pullback (𝟙 B.W)).obj Line[B] ≅ Line[B] :=
    (Scheme.Modules.pullbackId B.W).app Line[B]
  let pBpull : (Scheme.Modules.pullback (𝟙 B.W)).obj
      ((Scheme.Modules.pullback r).obj Line[A]) ≅
      (Scheme.Modules.pullback r).obj Line[A] :=
    (Scheme.Modules.pullbackId B.W).app ((Scheme.Modules.pullback r).obj Line[A])
  let bA : (Scheme.Modules.pullback r).obj Line[A] ≅
      (Scheme.Modules.pullback r).obj ((Scheme.Modules.pullback (𝟙 A.W)).obj Line[A]) :=
    ((Scheme.Modules.pullbackComp r (𝟙 A.W)).app Line[A]).symm
  let bB : (Scheme.Modules.pullback r).obj Line[A] ≅
      (Scheme.Modules.pullback (𝟙 B.W)).obj ((Scheme.Modules.pullback r).obj Line[A]) :=
    ((Scheme.Modules.pullbackComp (𝟙 B.W) r).app Line[A]).symm
  let P₁ := Scheme.Modules.pullback (𝟙 B.W)
  have hA1 : θAIA ≪≫ σIA = pA ≪≫ σA := by
    apply Iso.ext
    exact theta_identity_square f A hA
  have hB1 : θBIB ≪≫ σIB = pB ≪≫ σB := by
    apply Iso.ext
    exact theta_identity_square f B hB
  have hI : θIAIB ≪≫ σIB =
      (Scheme.Modules.pullback r).mapIso σIA ≪≫ δAB := by
    apply Iso.ext
    exact hid
  have hcongr : ∀ {r₁ r₂ : IB.W ⟶ A.W} [Etale r₁] [Etale r₂]
      (hr₁ : r₁ ≫ A.e = B.e) (hr₂ : r₂ ≫ A.e = B.e) (h : r₁ = r₂),
      (Scheme.Modules.pullbackCongr h).app Line[A] ≪≫
          (local_orientation_comparison_exists f A IB r₂ hr₂).exists.choose =
        (local_orientation_comparison_exists f A IB r₁ hr₁).exists.choose := by
    intro r₁ r₂ _ _ hr₁ hr₂ h
    subst h
    exact Iso.refl_trans _
  have hC1 : θAIB = bB ≪≫ P₁.mapIso θAB ≪≫ θBIB := by
    have hcong := hcongr (r₁ := 𝟙 B.W ≫ r) (r₂ := r)
      (by rw [Category.assoc, hr, Category.id_comp]) hr (Category.id_comp r)
    have hcoc := (local_orientation_comparison_cocycle f A B IB r (𝟙 B.W) hr
      (Category.id_comp B.e)).1
    have hE : (Scheme.Modules.pullbackCongr (Category.id_comp r)).app Line[A] ≪≫
        θAIB = bB ≪≫ P₁.mapIso θAB ≪≫ θBIB :=
      hcong.trans (by simpa only [bB, P₁] using hcoc)
    exact hE
  have hC2 : θAIB =
      bA ≪≫ (Scheme.Modules.pullback r).mapIso θAIA ≪≫ θIAIB := by
    have hcong := hcongr (r₁ := r ≫ 𝟙 A.W) (r₂ := r)
      (by rw [Category.assoc, Category.id_comp, hr]) hr (Category.comp_id r)
    have hcoc := (local_orientation_comparison_cocycle f A IA IB (𝟙 A.W) r
      (Category.id_comp A.e) hr).1
    have hE : (Scheme.Modules.pullbackCongr (Category.comp_id r)).app Line[A] ≪≫
        θAIB = bA ≪≫ (Scheme.Modules.pullback r).mapIso θAIA ≪≫ θIAIB :=
      hcong.trans (by simpa only [bA] using hcoc)
    exact hE
  have hpA : (Scheme.Modules.pullback r).mapIso pA.symm = bA := by
    apply Iso.ext
    exact Stacks.Conormal.pullback_map_pullbackId_inv_app (g := r) (C := Line[A])
  have hpB : pBpull.symm = bB := by
    apply Iso.ext
    exact Stacks.Conormal.pullbackId_inv_app_pullback_obj (g := r) (C := Line[A])
  have hpB_nat : P₁.mapIso θAB ≪≫ pB = pBpull ≪≫ θAB := by
    apply Iso.ext
    exact (Scheme.Modules.pullbackId B.W).hom.naturality θAB.hom
  have hpB_eq : pBpull.symm ≪≫ P₁.mapIso θAB = θAB ≪≫ pB.symm := by
    calc pBpull.symm ≪≫ P₁.mapIso θAB
        = pBpull.symm ≪≫ (P₁.mapIso θAB ≪≫ pB) ≪≫ pB.symm := by
          simp only [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
      _ = pBpull.symm ≪≫ (pBpull ≪≫ θAB) ≪≫ pB.symm := by
          rw [hpB_nat]
      _ = θAB ≪≫ pB.symm := by
          simp only [Iso.trans_assoc, Iso.symm_self_id_assoc]
  have hL : θAB ≪≫ pB.symm = bB ≪≫ P₁.mapIso θAB := by
    calc θAB ≪≫ pB.symm
        = pBpull.symm ≪≫ P₁.mapIso θAB := hpB_eq.symm
      _ = bB ≪≫ P₁.mapIso θAB := by rw [hpB]
  have hσA : σA = pA.symm ≪≫ θAIA ≪≫ σIA := by
    calc σA = pA.symm ≪≫ (pA ≪≫ σA) := by
          rw [← Iso.trans_assoc, Iso.symm_self_id, Iso.refl_trans]
      _ = pA.symm ≪≫ (θAIA ≪≫ σIA) := by rw [hA1.symm]
  have hσB : σB = pB.symm ≪≫ θBIB ≪≫ σIB := by
    calc σB = pB.symm ≪≫ (pB ≪≫ σB) := by
          rw [← Iso.trans_assoc, Iso.symm_self_id, Iso.refl_trans]
      _ = pB.symm ≪≫ (θBIB ≪≫ σIB) := by rw [hB1.symm]
  have hX : (Scheme.Modules.pullback r).mapIso θAIA ≪≫ θIAIB =
      bA.symm ≪≫ θAIB := by
    have h' : bA ≪≫ ((Scheme.Modules.pullback r).mapIso θAIA ≪≫ θIAIB) = θAIB := by
      simpa only [Iso.trans_assoc] using hC2.symm
    calc (Scheme.Modules.pullback r).mapIso θAIA ≪≫ θIAIB
        = bA.symm ≪≫ (bA ≪≫ ((Scheme.Modules.pullback r).mapIso θAIA ≪≫ θIAIB)) := by
          rw [← Iso.trans_assoc, Iso.symm_self_id, Iso.refl_trans]
      _ = bA.symm ≪≫ θAIB := by rw [h']
  have hleft : θAB ≪≫ σB =
      bB ≪≫ P₁.mapIso θAB ≪≫ θBIB ≪≫ σIB := by
    rw [hσB]
    calc θAB ≪≫ (pB.symm ≪≫ θBIB ≪≫ σIB)
        = (θAB ≪≫ pB.symm) ≪≫ θBIB ≪≫ σIB := by simp only [Iso.trans_assoc]
      _ = (bB ≪≫ P₁.mapIso θAB) ≪≫ θBIB ≪≫ σIB := by rw [hL]
      _ = bB ≪≫ P₁.mapIso θAB ≪≫ θBIB ≪≫ σIB := by simp only [Iso.trans_assoc]
  have hright : (Scheme.Modules.pullback r).mapIso σA ≪≫ δAB =
      bB ≪≫ P₁.mapIso θAB ≪≫ θBIB ≪≫ σIB := by
    calc (Scheme.Modules.pullback r).mapIso σA ≪≫ δAB
        = (Scheme.Modules.pullback r).mapIso
            (pA.symm ≪≫ θAIA ≪≫ σIA) ≪≫ δAB := by rw [hσA]
      _ = (Scheme.Modules.pullback r).mapIso pA.symm ≪≫
            (Scheme.Modules.pullback r).mapIso θAIA ≪≫
            ((Scheme.Modules.pullback r).mapIso σIA ≪≫ δAB) := by
          simp only [Functor.mapIso_trans, Iso.trans_assoc]
      _ = (Scheme.Modules.pullback r).mapIso pA.symm ≪≫
            (Scheme.Modules.pullback r).mapIso θAIA ≪≫
            (θIAIB ≪≫ σIB) := by rw [hI]
      _ = (Scheme.Modules.pullback r).mapIso pA.symm ≪≫
            ((Scheme.Modules.pullback r).mapIso θAIA ≪≫ θIAIB) ≪≫ σIB := by
          simp only [Iso.trans_assoc]
      _ = (Scheme.Modules.pullback r).mapIso pA.symm ≪≫
            (bA.symm ≪≫ θAIB) ≪≫ σIB := by rw [hX]
      _ = (Scheme.Modules.pullback r).mapIso pA.symm ≪≫
            bA.symm ≪≫ (bB ≪≫ P₁.mapIso θAB ≪≫ θBIB) ≪≫ σIB := by
          rw [hC1]
          simp only [Iso.trans_assoc]
      _ = bB ≪≫ P₁.mapIso θAB ≪≫ θBIB ≪≫ σIB := by
          rw [hpA]
          simp only [Iso.trans_assoc]
          simp
  exact congrArg Iso.hom (hleft.trans hright.symm)

end HodgeAtoms
