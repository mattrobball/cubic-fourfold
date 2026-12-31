module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_coherence

public section
open CategoryTheory MonoidalCategory MonoidalClosed
namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "Dual[" X "]" => (ihom X).obj (𝟙_ _)

/-- The duality equation for a kernel is preserved under a monoidal square.
The first-factor map on the new square is the one defining its base-change mate. -/
theorem traceKernel_transport
    {C D T L : Type*} [Category* C] [Category* D] [Category* T] [Category* L]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory T] [MonoidalCategory L]
    [MonoidalClosed C] [MonoidalClosed D] [MonoidalClosed T] [MonoidalClosed L]
    (F : C ⥤ D) (G : C ⥤ T) (P : D ⥤ L) (Q : T ⥤ L)
    [F.Monoidal] [G.Monoidal] [P.Monoidal] [Q.Monoidal]
    (e : G ⋙ Q ≅ F ⋙ P) [NatTrans.IsMonoidal e.hom]
    {W E : C} {V A : D} (v : F.obj W ⟶ V)
    (b : A ⟶ Dual[V]) (l : E ⟶ Dual[W]) (k : A ⟶ F.obj E)
    (hk : k ≫ F.map l ≫ monoidalInternalDualComparison F W =
      b ≫ (pre v).app (𝟙_ D)) :
    (P.map k ≫ e.inv.app E) ≫
        Q.map (G.map l ≫ monoidalInternalDualComparison G W) ≫
          monoidalInternalDualComparison Q (G.obj W) =
      (P.map b ≫ monoidalInternalDualComparison P V) ≫
        (pre (e.hom.app W ≫ P.map v)).app (𝟙_ L) := by
  have hs := (monoidalInternalDualCoherence (G ⋙ Q) (F ⋙ P) (𝟭 L) W W (𝟙 W) e).2.2.2
  have hF : NatTrans.IsMonoidal (Iso.refl F).hom := by change NatTrans.IsMonoidal (𝟙 _); infer_instance
  have hG : NatTrans.IsMonoidal (Iso.refl G).hom := by change NatTrans.IsMonoidal (𝟙 _); infer_instance
  have hP : NatTrans.IsMonoidal (Iso.refl P).hom := by change NatTrans.IsMonoidal (𝟙 _); infer_instance
  have hf := (monoidalInternalDualCoherence F F P W W (𝟙 W) (Iso.refl F)).2.2.1
  have hg := (monoidalInternalDualCoherence G G Q W W (𝟙 W) (Iso.refl G)).2.2.1
  rw [hf, hg] at hs
  have hn := e.inv.naturality l
  change P.map (F.map l) ≫ e.inv.app _ = e.inv.app E ≫ Q.map (G.map l) at hn
  have hv := (monoidalInternalDualCoherence P P (𝟭 L) _ _ v (Iso.refl P)).1
  rw [Q.map_comp, Category.assoc, Category.assoc (Q.map (G.map l)),
    ← hs, ← Category.assoc (e.inv.app E), ← hn, Category.assoc (P.map (F.map l)),
    Iso.inv_hom_id_app_assoc, pre_map, NatTrans.comp_app]
  rw [Category.assoc (P.map b), ← Category.assoc (monoidalInternalDualComparison P V), ← hv]
  simp only [Category.assoc]
  rw [← Category.assoc (P.map (F.map l)), ← P.map_comp, ← Category.assoc (P.map k),
    ← P.map_comp, hk, P.map_comp, Category.assoc]

end HodgeAtoms.Stack
