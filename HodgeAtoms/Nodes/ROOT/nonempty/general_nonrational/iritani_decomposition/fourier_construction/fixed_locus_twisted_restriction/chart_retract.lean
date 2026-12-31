module
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.torsor_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.action_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_projector
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.value_base_change
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g


set_option cleanup.letToHave false in
/-- Restriction of the marked relative summand to an ordering chart.
The absolute fixed projector is required only on this chart. The relative
retraction also accounts for the relabelling of the prestable base. -/
theorem bigJFixed_chart_retract {X Z W U : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hZ : IsDeligneMumford Z)
    (hW : IsDeligneMumford W) (hU : IsDeligneMumford U)
    (p a : StackInGroupoids.Hom Z X) (j : StackInGroupoids.Hom W Z)
    (τ : StackInGroupoids.Hom W X) (ep : Cell(W,X;j.vcomp p,τ)) (ea : Cell(W,X;j.vcomp a,τ))
    (w : StackInGroupoids.Hom U W) (k : StackInGroupoids.Hom U Z)
    (r : StackInGroupoids.Hom U X) (c : Cell(U,X;w.vcomp τ,r)) (α : Cell(U,Z;k,w.vcomp j))
    (jp : Cell(U,X;k.vcomp p,r)) (ja : Cell(U,X;k.vcomp a,r))
    (hp : jp = Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) α p ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) w j p ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) w ep ≪≫ c)
    (ha : ja = Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) α a ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) w j a ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) w ea ≪≫ c)
    {B : StackInGroupoids.{0}} (hB : IsAlgebraicStack B)
    (g : StackInGroupoids.Hom X B) (q : StackInGroupoids.Hom W B)
    (f : StackInGroupoids.Hom U B)
    (b : Cell(W,B;τ.vcomp g,q.vcomp (𝟙 B.toSchPseudofunctor)))
    (cf : Cell(U,B;w.vcomp q,f.vcomp (𝟙 B.toSchPseudofunctor)))
    (A : RelativePerfectObstructionTheory g hX hB)
    (E : RelativePerfectObstructionTheory q hW hB)
    {K : D[X]} (δ : (dmStackDerivedPullback p hX hZ).obj K ≅ (dmStackDerivedPullback a hX hZ).obj K)
    (y : K ⟶ DerivedCategory.Q.obj A.resolution) :
    let H := dmStackDerivedPullback τ hX hW
    let G := dmStackDerivedPullback r hX hU
    let L := dmStackDerivedPullback w hW hU
    let u := (dmEtaleDerivedTriangleComparison p j τ ep hZ hX hW).inv.app K ≫
      (dmStackDerivedPullback j hZ hW).map δ.hom ≫
      (dmEtaleDerivedTriangleComparison a j τ ea hZ hX hW).hom.app K
    let t := (dmEtaleDerivedTriangleComparison p k r jp hZ hX hU).inv.app K ≫
      (dmStackDerivedPullback k hZ hU).map δ.hom ≫
      (dmEtaleDerivedTriangleComparison a k r ja hZ hX hU).hom.app K
    ∀ {N : D[W]} (Q : Retract N (H.obj (DerivedCategory.Q.obj A.resolution)))
      (d : H.obj (DerivedCategory.Q.obj A.resolution) ⟶ H.obj (DerivedCategory.Q.obj A.resolution))
      (e : DerivedCategory.Q.obj E.resolution ≅ N),
      H.map A.morphism ≫ (RelativeDmCotangentDescent hX hW hB hB g q τ (𝟙 _) b
        A.presentation E.presentation).val = Q.r ≫ e.inv ≫ E.morphism →
      Q.i ≫ d = 0 → d ≫ Q.r = 0 → IsIso (d + Q.r ≫ Q.i) →
      (u - 𝟙 _) ≫ H.map y = H.map y ≫ d →
    ∀ {O : D[U]} (P : Retract O (G.obj K)), P.i ≫ (t - 𝟙 _) = 0 → (t - 𝟙 _) ≫ P.r = 0 →
      IsIso (t - 𝟙 _ + P.r ≫ P.i) →
    ∃ (c₀ : Cell(U,B;r.vcomp g,f.vcomp (𝟙 B.toSchPseudofunctor)))
      (R : Retract (L.obj (DerivedCategory.Q.obj E.resolution)) (G.obj (DerivedCategory.Q.obj A.resolution))),
      G.map y ≫ R.r ≫ R.i = P.r ≫ P.i ≫ G.map y ∧
      ∀ J : RelativeDmCotangentPresentation f,
        G.map A.morphism ≫ (RelativeDmCotangentDescent hX hU hB hB g f r (𝟙 _) c₀ A.presentation J).val =
          R.r ≫ L.map E.morphism ≫ (RelativeDmCotangentDescent hW hU hB hB q f w (𝟙 _) cf E.presentation J).val := by
  intro H G L u t N Q d e hq hi hr ht hy O P h₁ h₂ h₃
  let cmp := (dmEtaleDerivedTriangleComparison τ w r c hW hX hU).symm
  have hadd : L.Additive := dmStackDerivedPullback_additive w hW hU
  have hu : t = cmp.hom.app K ≫ L.map u ≫ cmp.inv.app K :=
    bigJFixed_action_restriction hX hZ hW hU p a j τ ep ea w k r c α jp ja hp ha K δ
  have hv : (t - 𝟙 _) ≫ cmp.hom.app K = cmp.hom.app K ≫ L.map (u - 𝟙 _) := by
    erw [hu, Preadditive.sub_comp, Category.id_comp, L.map_sub, L.map_id, Preadditive.comp_sub,
      Category.comp_id, Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  obtain ⟨R,hR,ho⟩ := bigJFixed_chart_projector L Q d hi hr ht (H.map y) (u - 𝟙 _) hy
    (cmp.app _) (L.mapIso e) (cmp.app K) (G.map y) (cmp.hom.naturality y) P (t - 𝟙 _) hv h₁ h₂ h₃
  obtain ⟨c₀,hc₀⟩ := bigJFixed_chart_arrow hX hW hU hB g q f τ w r b cf c A E (Q.r ≫ e.inv)
    (by rw [Category.assoc]; exact hq)
  refine ⟨c₀,R,ho,fun J => ?_⟩
  rw [hR, Functor.mapIso_inv, ← L.map_comp]
  exact hc₀ J
end HodgeAtoms.Stack
