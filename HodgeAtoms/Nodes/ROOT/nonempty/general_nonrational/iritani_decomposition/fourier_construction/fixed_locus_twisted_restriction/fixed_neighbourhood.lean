module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.torsion_subgroup
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.invariant_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.affine_fixed
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization
import StacksFrontier.AlgebraicGeometry.FunctorsAndMorphisms.IntegralTransformQcoh.DiagonalSurjection
public section
open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.SplitTorus
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj
namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "T" => Grp.X (groupScheme ℂ (ULift.{0} (Fin 1)))

set_option backward.isDefEq.respectTransparency false in
/-- Every fixed map into a smooth separated Noetherian complex scheme
factors locally through a connected smooth fixed scheme. The test
scheme itself need not be reduced or locally of finite type. -/
theorem bigJFixed_fixed_neighbourhood (Y : Over S) [IsNoetherian Y.left]
    [IsSeparated Y.hom] [Smooth Y.hom] [ModObj T Y]
    (U : Over S) (f : U ⟶ Y) (hf : f ∈ (fixedPointFunctor T Y).obj (op U)) (x : U.left) :
    ∃ (V : Scheme.{0}) (u : V ⟶ U.left), IsOpenImmersion u ∧ x ∈ Set.range u ∧
    ∃ (Z : Over S) (j : Z ⟶ Y), Smooth Z.hom ∧ ConnectedSpace Z.left ∧
      j ∈ (fixedPointFunctor T Y).obj (op Z) ∧ ∃ t : V ⟶ Z.left, t ≫ j.left = u ≫ f.left := by
  obtain ⟨G,grp,fin,σ,test⟩ := bigJFixed_torsion_subgroup Y
  have h (g : G) : f.left ≫ (σ g).asIso.hom.left = f.left :=
    congrArg Over.Hom.left ((test U f).mp hf g)
  obtain ⟨A,ρ,aff,mem,eq⟩ := bigJFixed_invariant_open Y σ (f.left x)
    (fun g => congrArg (fun m : U.left ⟶ Y.left => m x) (h g))
  have : IsAffine A.toScheme := aff
  have hover (g) : (ρ g).asIso.hom ≫ A.ι ≫ Y.hom = A.ι ≫ Y.hom := by
    rw [← Category.assoc,eq,Category.assoc,Over.w]
  have unit : IsUnit (Nat.card G : Γ(S, ⊤)) := by
    have hu : IsUnit (Nat.card G : ℂ) := isUnit_iff_ne_zero.mpr (by exact_mod_cast Nat.card_pos.ne')
    simpa using hu.map (Scheme.ΓSpecIso (.of ℂ)).inv.hom
  obtain ⟨Z,i,sm,fix,fac⟩ := bigJFixed_affine_fixed (A.ι ≫ Y.hom) ρ hover unit
  let B := f.left ⁻¹ᵁ A
  let y : B.toScheme := ⟨x,mem⟩
  have sub : Set.range (B.ι ≫ f.left) ⊆ Set.range A.ι := by
    rw [A.range_ι]
    rintro _ ⟨z,rfl⟩
    exact z.property
  let b := IsOpenImmersion.lift A.ι (B.ι ≫ f.left) sub
  have hb : b ≫ A.ι = B.ι ≫ f.left := IsOpenImmersion.lift_fac _ _ _
  have inv (g) : b ≫ (ρ g).asIso.hom = b := by
    apply (cancel_mono A.ι).mp
    rw [Category.assoc,eq,← Category.assoc,hb,Category.assoc,h]
  obtain ⟨t,ht⟩ := fac _ b inv
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian (i ≫ A.ι ≫ Y.hom)
  let C : Z.Opens := ⟨connectedComponent (t y),
    Stacks.Chow.isOpen_connectedComponent_of_isLocallyNoetherian _⟩
  let V := t ⁻¹ᵁ C
  let W := Over.mk (C.ι ≫ i ≫ A.ι ≫ Y.hom)
  let j : W ⟶ Y := Over.homMk (C.ι ≫ i ≫ A.ι) (by simp [W])
  refine ⟨V.toScheme,V.ι ≫ B.ι,inferInstance,⟨⟨y,mem_connectedComponent⟩,rfl⟩,
    W,j,?_,?_,(test W j).mpr ?_,?_⟩
  · change Smooth (C.ι ≫ i ≫ A.ι ≫ Y.hom)
    infer_instance
  · exact isConnected_iff_connectedSpace.mp (isConnected_connectedComponent (x := t y))
  · intro g
    apply Over.OverMorphism.ext
    change (C.ι ≫ i ≫ A.ι) ≫ (σ g).asIso.hom.left = C.ι ≫ i ≫ A.ι
    rw [Category.assoc,Category.assoc,← eq,← Category.assoc i,fix]
  · have sub' : Set.range (V.ι ≫ t) ⊆ Set.range C.ι := by
      rw [C.range_ι]
      rintro _ ⟨z,rfl⟩
      exact z.property
    refine ⟨IsOpenImmersion.lift C.ι (V.ι ≫ t) sub',?_⟩
    change _ ≫ C.ι ≫ i ≫ A.ι = _
    rw [← Category.assoc,IsOpenImmersion.lift_fac,Category.assoc,← Category.assoc t,ht,hb,
      Category.assoc]
end HodgeAtoms
