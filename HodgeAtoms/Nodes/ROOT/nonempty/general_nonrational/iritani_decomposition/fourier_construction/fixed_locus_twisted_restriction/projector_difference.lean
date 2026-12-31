module
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.reynolds_data.unit_action_shift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.prestable_transport

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1

/-- Subtracting the same character on every object preserves all four
commuting squares, including the shifted test through the inverse action. -/
theorem bigJFixed_projector_difference {M : StackInGroupoids.{0}}
    (σ : SheafOfModules.unit (ringCatSheaf (structureSheafCommRing M.toSchPseudofunctor)) ⟶
      SheafOfModules.unit (ringCatSheaf (structureSheafCommRing M.toSchPseudofunctor)))
    {U V S T K X Y Z F : DerivedCategory (DifferentialStackModules M)}
    {a : U ⟶ V} {b : V ⟶ S} {j : S ⟶ U⟦(1 : ℤ)⟧}
    (full : Triangle.mk a b j ∈ distTriang _) (r : U ⟶ K)
    (hs : S.IsGE (-1)) (ht : S.IsLE 0)
    (hr : ∀ i : ℤ, 0 ≤ i → IsIso ((homologyFunctor (DifferentialStackModules M) i).map r))
    (u : U ⟶ U) (v : V ⟶ V) (k d : K ⟶ K) (e : S ≅ T) (x : T ⟶ T)
    (l : V ⟶ F) (t : F ⟶ T) (w : F ⟶ F)
    (ha : u ≫ a = a ≫ v) (hk : u ≫ r = r ≫ k) (hd : d ≫ k = 𝟙 _)
    (hb : b ≫ e.hom = l ≫ t) (hv : v ≫ l = l ≫ w) (hw : w ≫ t = t ≫ x)
    (hj : x ≫ (e.inv ≫ j ≫ r⟦(1 : ℤ)⟧') ≫ d⟦(1 : ℤ)⟧' = e.inv ≫ j ≫ r⟦(1 : ℤ)⟧')
    (A : Retract X U) (B : Retract Y V) (D : Retract Z K)
    (hA : bigJFixed_spectral_retract (u - derivedUnitAction (Z := M) σ U) A)
    (hB : bigJFixed_spectral_retract (v - derivedUnitAction (Z := M) σ V) B)
    (hD : bigJFixed_spectral_retract (k - derivedUnitAction (Z := M) σ K) D) :
    let z := x - derivedUnitAction (Z := M) σ T
    ∃ (W : DerivedCategory (DifferentialStackModules M)) (P : Retract W S) (Q : Retract W T),
      b ≫ P.r ≫ P.i = B.r ≫ B.i ≫ b ∧
      j ≫ A.r⟦(1 : ℤ)⟧' ≫ A.i⟦(1 : ℤ)⟧' = P.r ≫ P.i ≫ j ∧
      bigJFixed_spectral_retract ((z ≫ z) ≫ z ≫ z) Q ∧
      b ≫ e.hom ≫ Q.r ≫ Q.i = B.r ≫ B.i ≫ b ≫ e.hom ∧ IsIso (P.i ≫ e.hom ≫ Q.r) := by
  intro z
  have hx : v ≫ b ≫ e.hom = b ≫ e.hom ≫ x := by
    rw [hb, ← Category.assoc, hv, Category.assoc, hw, ← Category.assoc b, hb, Category.assoc]
  have ht' : x ≫ e.inv ≫ j ≫ r⟦(1 : ℤ)⟧' = e.inv ≫ j ≫ r⟦(1 : ℤ)⟧' ≫ k⟦(1 : ℤ)⟧' := by
    have he := congrArg (· ≫ k⟦(1 : ℤ)⟧') hj
    simpa only [Category.assoc, ← Functor.map_comp, hd, CategoryTheory.Functor.map_id,
      Category.comp_id] using he
  refine bigJFixed_prestable_transport full r hs ht hr _ _ _ e z ?_ ?_ ?_ ?_ A B D hA hB hD
  · rw [Preadditive.sub_comp,Preadditive.comp_sub,ha,derivedUnitAction_naturality]
  · rw [Preadditive.sub_comp,Preadditive.comp_sub,hk,derivedUnitAction_naturality]
  · unfold z
    rw [Preadditive.sub_comp,derivedUnitAction_naturality,hx,Category.assoc,
      Preadditive.comp_sub,Preadditive.comp_sub]
  · unfold z
    rw [Preadditive.sub_comp,derivedUnitAction_naturality,derivedUnitAction_shift,ht',
      Functor.map_sub,Preadditive.comp_sub,Preadditive.comp_sub,Preadditive.comp_sub]
    simp only [Category.assoc]

end HodgeAtoms.Stack
