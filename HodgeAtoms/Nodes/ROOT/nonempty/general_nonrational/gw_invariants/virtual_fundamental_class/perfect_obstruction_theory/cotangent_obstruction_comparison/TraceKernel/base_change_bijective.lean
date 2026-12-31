module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison
public import Mathlib.CategoryTheory.Adjunction.Mates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.kernel_bijective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.kernel_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.projection_mate
import TauCeti.CategoryTheory.Monoidal.Rigid.Functor

public section
open CategoryTheory MonoidalCategory MonoidalClosed Functor.OplaxMonoidal
namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "Dual[" X "]" => (ihom X).obj (𝟙_ _)

/-- After base change, pullback followed by precomposition with the transported
kernel is bijective whenever the base-change mate and test projection are invertible. -/
theorem traceKernel_baseChange_bijective
    {C D T L : Type*} [Category* C] [Category* D] [Category* T] [Category* L]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory T] [MonoidalCategory L]
    [SymmetricCategory T] [SymmetricCategory L]
    [MonoidalClosed C] [MonoidalClosed D] [MonoidalClosed T] [MonoidalClosed L]
    {F : C ⥤ D} (G : C ⥤ T) (P : D ⥤ L) {Q : T ⥤ L}
    [F.Monoidal] [G.Monoidal] [P.Monoidal] [Q.Braided]
    {R : D ⥤ C} {S : L ⥤ T} (a : F ⊣ R) (c : Q ⊣ S)
    (e : G ⋙ Q ≅ F ⋙ P) [NatTrans.IsMonoidal e.hom]
    {E : C} {V A : D} (B : D) [ExactPairing B V]
    (b : A ⟶ Dual[V]) [IsIso b] (l : E ⟶ Dual[R.obj V]) [IsIso l]
    (k : A ⟶ F.obj E)
    (hk : k ≫ F.map l ≫ monoidalInternalDualComparison F (R.obj V) =
      b ≫ (pre (a.counit.app V)).app (𝟙_ D))
    (Z : T) [ExactPairing Z (G.obj (R.obj V))]
    [IsIso (monoidalInternalDualComparison G (R.obj V))]
    [IsIso ((mateEquiv a c e.hom).app V)]
    (K : T)
    [IsIso (c.homEquiv (S.obj (P.obj V) ⊗ K) (P.obj V ⊗ Q.obj K)
      (δ Q (S.obj (P.obj V)) K ≫ c.counit.app (P.obj V) ▷ Q.obj K))] :
    Function.Bijective (fun x : G.obj E ⟶ K => (P.map k ≫ e.inv.app E) ≫ Q.map x) := by
  let v : Q.obj (G.obj (R.obj V)) ⟶ P.obj V := e.hom.app (R.obj V) ≫ P.map (a.counit.app V)
  let b' := P.map b ≫ monoidalInternalDualComparison P V
  let l' := G.map l ≫ monoidalInternalDualComparison G (R.obj V)
  let χ := monoidalInternalDualComparison Q (G.obj (R.obj V))
  have hχ : IsIso χ := monoidalInternalDualComparison_isIso Q _ Z
  have hb := monoidalInternalDualComparison_isIso P V B
  have hb' : IsIso b' := by dsimp only [b']; infer_instance
  have hl' : IsIso l' := by dsimp only [l']; infer_instance
  let pair := P.mapExactPairing B V
  have hp : IsIso (c.homEquiv (G.obj (R.obj V) ⊗ K) (P.obj V ⊗ Q.obj K)
      (δ Q (G.obj (R.obj V)) K ≫ v ▷ Q.obj K)) := by
    dsimp only [v]
    rw [traceKernel_projection_mate a c e.hom V K]
    infer_instance
  have ht : (P.map k ≫ e.inv.app E) ≫ Q.map l' ≫ χ =
      b' ≫ (pre v).app (𝟙_ L) :=
    traceKernel_transport F G P Q e (a.counit.app V) b l k hk
  have he : P.map k ≫ e.inv.app E =
      b' ≫ (pre v).app (𝟙_ L) ≫ inv χ ≫ Q.map (inv l') := by
    rw [← Category.assoc b', ← ht]
    simp only [Category.assoc, IsIso.hom_inv_id_assoc, ← Q.map_comp, IsIso.hom_inv_id,
      Q.map_id]
    erw [Category.comp_id]
  rw [he]
  exact traceKernel_bijective (V := P.obj V) (W := G.obj (R.obj V)) (K := K) c (P.obj B) Z v b' l'

end HodgeAtoms.Stack
