module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.dualityTargetTransport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_trace_vector_bundle_duality_public.traceDualityMorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.traceDualityMorphism_baseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.dualTensorTransport_eval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.monoidalSquare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.closed_monoidal_trace_bijective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.closed_monoidal_trace_bijective.api

public noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed
namespace HodgeAtoms

/-- Transport a transposed dual evaluation pairing along a monoidal square.
The trace on the second side is obtained by inverting the mate on the coefficient. -/
theorem traceDualityOfMonoidalMate
    {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B']
    [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory A'] [MonoidalCategory B']
    [BraidedCategory A] [BraidedCategory B] [BraidedCategory A'] [BraidedCategory B']
    [MonoidalClosed A] [MonoidalClosed B] [MonoidalClosed A'] [MonoidalClosed B']
    {L : B ⥤ A} {R : A ⥤ B} (adj : L ⊣ R) {L' : B' ⥤ A'} {R' : A' ⥤ B'}
    (adj' : L' ⊣ R') [L.Monoidal] [L'.Monoidal]
    (K : A ⥤ A') (G : B ⥤ B') [K.Braided] [G.Braided]
    (s : G ⋙ L' ⟶ L ⋙ K) [NatTrans.IsMonoidal s] (b : R ⋙ G ⟶ K ⋙ R')
    (hb : ∀ X : A, L'.map (b.app X) ≫ adj'.counit.app (K.obj X) =
      s.app (R.obj X) ≫ K.map (adj.counit.app X))
    {V H : A} {U : B} {V' : A'} {U' : B'} (a : K.obj V ≅ V')
    (tr : R.obj H ⟶ U) (u : G.obj U ⟶ U') [IsIso (b.app H)]
    [IsIso (b.app V ≫ R'.map a.hom)]
    (d : R.obj ((ihom V).obj (𝟙_ A) ⊗ H) ⟶ (ihom (R.obj V)).obj U)
    (d' : R'.obj ((ihom V').obj (𝟙_ A') ⊗ K.obj H) ⟶ (ihom (R'.obj V')).obj U')
    (hd : d = traceDualityMorphism adj
      ((β_ ((ihom V).obj (𝟙_ A) ⊗ H) V).hom ≫ (α_ V ((ihom V).obj (𝟙_ A)) H).inv ≫
        ((ihom.ev V).app (𝟙_ A) ▷ H) ≫ (λ_ H).hom) tr)
    (hd' : d' = traceDualityMorphism adj' (Stack.traceEvalPair V' (K.obj H))
      (inv (b.app H) ≫ G.map tr ≫ u)) :
    G.map d ≫ dualityTargetTransport G (asIso (b.app V ≫ R'.map a.hom)) u =
      (b.app ((ihom V).obj (𝟙_ A) ⊗ H) ≫
        R'.map (dualTensorTransport K a (𝟙 (K.obj H)))) ≫ d' := by
  rw [hd, hd']
  refine traceDualityMorphism_baseChange adj adj' b
    (baseChange_lax_tensor adj adj' s b hb (monoidalSquare s))
    _ tr _ _ (dualTensorTransport K a (𝟙 (K.obj H))) a.hom (𝟙 (K.obj H)) u
    ?_ ?_ (asIso (b.app V ≫ R'.map a.hom)) rfl
  · rw [Stack.traceEvalPair_eq]
    exact dualTensorTransport_eval K a (𝟙 (K.obj H))
  · erw [R'.map_id, Category.id_comp, IsIso.hom_inv_id_assoc]

end HodgeAtoms
