module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_domain.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_regular
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ground_triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_amplitude
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_ground
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_extension
import HodgeAtoms.Nodes.def.chow.is_two_cartesian_swap

public section
namespace HodgeAtoms.Stack
open AlgebraicGeometry CategoryTheory Limits Pretriangulated DerivedCategory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X


local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)

local notation "S₀" => Spec (CommRingCat.of ℂ)

/-- The map from the centre to the product starts the extension by the
sum of the arm domains with their prescribed absolute boundary. -/
theorem bigJFixed_based_product_end {a b c : ℤ} {Q A B D : StackOver S₀}
    (hQ : IsSeparatedDMFiniteType Q) (pr : dmFiniteTypeProperStacks.IsProperStack Q)
    (hS : IsAlgebraicStack (schemeStack S₀)) (H : RelativeDmCotangentPresentation Q.toBase)
    (hA : SmoothAlgebraicStackOfDimension A a) (hB : SmoothAlgebraicStackOfDimension B b)
    (hD : SmoothAlgebraicStackOfDimension D c) (dim : c = b+a)
    (u : StackOver.Hom D A) (v : StackOver.Hom D B)
    (cart : IsTwoCartesian v.left u.left B.toBase A.toBase)
    (p : St Q.X ⟶ St A.X) (q : St Q.X ⟶ St B.X) (k : St Q.X ⟶ St D.X)
    (e : 𝟙 _ ≫ p ≅ k ≫ u.left) (f : 𝟙 _ ≫ q ≅ k ≫ v.left)
    (P : RelativeDmCotangentPresentation p) (L : RelativeDmCotangentPresentation k)
    (F : RelativeDmCotangentPresentation (p ≫ A.toBase))
    (J : RelativeDmCotangentPresentation (k ≫ D.toBase))
    (T : StackCotangentTransitivityForComposite p A.toBase hQ.1 hA.1 hS P F)
    (V : StackCotangentTransitivityForComposite k D.toBase hQ.1 hD.1 hS L J)
    (hF : F.base = schemeStackSmoothAtlas _) (hJ : J.base = schemeStackSmoothAtlas _)
    (o : 𝟙 _ ≫ Q.toBase ≅ p ≫ A.toBase) (w : 𝟙 _ ≫ Q.toBase ≅ k ≫ D.toBase)
    {G : D[Q.X]} (i : G ≅ P.cotangentObject hQ.1 hA.1)
    (p₀ : H.cotangentObject hQ.1 hS ⟶ G)
    (hp : p₀ ≫ i.hom = bigJFixed_loop_map (X := Q.X) (C := schemeStack S₀) (D := A.X)
      (p := Q.toBase) (q := p) hQ.1 hS hA.1 A.toBase o H P)
    {Y : D[Q.X]} (m : Y ⟶ (H.cotangentObject hQ.1 hS)⟦(1 : ℤ)⟧)
    (arm : bigJFixed_based_domain (Q := Q) (B := B) hQ.1 hS H hB.1 q m) :
    let c₀ := i.hom ≫ bigJFixed_loop_map (X := Q.X) (C := A.X) (D := D.X)
      (p := p) (q := k) hQ.1 hA.1 hD.1 u.left e P L
    p₀ ≫ c₀ = bigJFixed_loop_map (X := Q.X) (C := schemeStack S₀) (D := D.X)
      (p := Q.toBase) (q := k) hQ.1 hS hD.1 D.toBase w H L ∧
    ∃ t : L.cotangentObject hQ.1 hD.1 ⟶ Y, Triangle.mk c₀ t (m ≫ p₀⟦(1 : ℤ)⟧') ∈ distTriang D[Q.X] := by
  intro c₀
  have hi := bigJFixed_loop_ground hQ.1 hS hA.1 hD.1 o e w (eqToIso (Over.w u)) H P L
  have hc : p₀ ≫ c₀ = bigJFixed_loop_map (X := Q.X) (C := schemeStack S₀) (D := D.X)
      (p := Q.toBase) (q := k) hQ.1 hS hD.1 D.toBase w H L := by
    unfold c₀
    rw [← Category.assoc,hp,hi]
  refine ⟨hc,?_⟩
  obtain ⟨q',α,R,K,U,j,d',hK,hm⟩ := (bigJFixed_based_domain_iff (Q := Q) (B := B)
    hQ.1 hS H hB.1 q m).mp arm
  let d := (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (p ≫ A.toBase)) ≪≫ o.symm ≪≫ (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) Q.toBase) ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) Q.toBase).symm
  let z := (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (k ≫ D.toBase)) ≪≫ w.symm ≪≫ (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) Q.toBase) ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) Q.toBase).symm
  let f' := Bicategory.whiskerLeftIso (𝟙 (St Q.X)) α ≪≫ f
  have hD' : SmoothAlgebraicStackOfDimension D (a+b) := by rw [add_comm, ← dim]; exact hD
  let m₀ := T.middle ≫ (bigJFixed_loop_map hQ.1 hS hS (𝟙 _) d F H)⟦(1 : ℤ)⟧'
  obtain ⟨s,hs,hs'⟩ := bigJFixed_based_sum hQ.1 hA hB hD' u v (isTwoCartesian_swap cart)
    p q' k e f' P R L hS F K J T U V hF hK hJ H d d' z (Iso.refl _) j
      (m := m₀) (Category.id_comp _).symm hm
  have ha := bigJFixed_ground_triangle hQ.1 hS hA.1 H T o d
  have hb := bigJFixed_ground_triangle hQ.1 hS hD.1 H V w z
  have hat : Triangle.mk p₀ (i.hom ≫ T.transitivity) m₀ ∈ distTriang D[Q.X] := by
    refine isomorphic_distinguished _ ha _ (Triangle.isoMk _ _ (Iso.refl _) i (Iso.refl _)
      ?_ ?_ ?_)
    · exact hp.trans (Category.id_comp _).symm
    · exact Category.comp_id _
    · simp [m₀]
  have ht := bigJFixed_domain_amplitude hQ.1 hA.1 hS p A.toBase P F T hA.2.1
  refine bigJFixed_product_extension hat hb s c₀ hc ?_ hs' (bigJFixed_product_regular hQ pr ht)
  simp only [Iso.refl_inv,Category.comp_id] at hs
  rw [Category.assoc,hs]
  exact (Category.assoc _ _ _).symm
end HodgeAtoms.Stack
