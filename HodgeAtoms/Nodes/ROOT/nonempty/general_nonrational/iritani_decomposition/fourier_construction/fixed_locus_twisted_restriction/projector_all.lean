module
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.reynolds_data.unit_action_shift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.projector_difference

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.invariant_source
public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1

/-- A distinguished triangle on the chosen summands, both before and
after replacing the last vertex by its fourth-power spectral retract. -/
theorem bigJFixed_projector_all {M : StackInGroupoids.{0}}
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
      b ≫ e.hom ≫ Q.r ≫ Q.i = B.r ≫ B.i ≫ b ≫ e.hom ∧ IsIso (P.i ≫ e.hom ≫ Q.r) ∧
      a ≫ B.r ≫ B.i = A.r ≫ A.i ≫ a ∧
      r ≫ D.r ≫ D.i = A.r ≫ A.i ≫ r ∧
      Triangle.mk (A.i ≫ a ≫ B.r) (B.i ≫ b ≫ P.r) (P.i ≫ j ≫ A.r⟦(1 : ℤ)⟧') ∈ distTriang _ ∧
      ∃ δ, Triangle.mk (A.i ≫ a ≫ B.r) (B.i ≫ b ≫ e.hom ≫ Q.r) δ ∈ distTriang _ := by
  intro z
  obtain ⟨W,P,Q,hb',hj',hq,he,hi⟩ := bigJFixed_projector_difference σ full r hs ht hr u v k d
    e x l t w ha hk hd hb hv hw hj A B D hA hB hD
  obtain ⟨ai,ar,au⟩ := (bigJFixed_spectral_retract_iff ..).mp hA
  obtain ⟨bi,br,bu⟩ := (bigJFixed_spectral_retract_iff ..).mp hB
  obtain ⟨di,dr,du⟩ := (bigJFixed_spectral_retract_iff ..).mp hD
  have pa := bigJFixed_projector_compatibility A B _ _ ai ar bi br au bu a
    (by rw [Preadditive.sub_comp,Preadditive.comp_sub,ha,derivedUnitAction_naturality])
  have pr := bigJFixed_projector_compatibility A D _ _ ai ar di dr au du r
    (by rw [Preadditive.sub_comp,Preadditive.comp_sub,hk,derivedUnitAction_naturality])
  have htri := bigJFixed_retract_triangle full A B P pa hb' hj'
  let g := asIso (P.i ≫ e.hom ≫ Q.r)
  refine ⟨W,P,Q,hb',hj',hq,he,hi,pa,pr,htri,g.inv ≫ P.i ≫ j ≫ A.r⟦(1 : ℤ)⟧',?_⟩
  refine isomorphic_distinguished _ htri _
    (Triangle.isoMk _ _ (Iso.refl X) (Iso.refl Y) g ?_ ?_ ?_).symm
  · simp
  · change (B.i ≫ b ≫ P.r) ≫ (P.i ≫ e.hom ≫ Q.r) = 𝟙 _ ≫ B.i ≫ b ≫ e.hom ≫ Q.r
    simp only [Category.assoc,Category.id_comp]
    rw [← Category.assoc P.r, ← Category.assoc b, hb']
    simp only [Category.assoc,B.retract_assoc]
  · change (P.i ≫ j ≫ A.r⟦(1 : ℤ)⟧') ≫ (𝟙 X)⟦(1 : ℤ)⟧' = g.hom ≫ g.inv ≫ _
    rw [CategoryTheory.Functor.map_id,Category.comp_id,Iso.hom_inv_id_assoc]

end HodgeAtoms.Stack
