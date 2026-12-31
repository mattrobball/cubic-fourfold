module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.graph_vectors.api
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.power
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.descend
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.rank_two_coordinates.cocharacter
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.equivariant

public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "G₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "G₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 2))
local notation "𝔼[" n "]" => (Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ) : Type)

/-- The power graph in standard coordinates gives a morphism of torsors along
the cocharacter and descends to their quotient bases. -/
theorem exists_powerGraph_map (s i j : ℕ)
    {U V B D : Over S} [ModObj (G₁).X U] [ModObj (G₂).X V]
    [AlgebraicGeometry.IsReduced ((G₁).X ⊗ U).left]
    [LocallyOfFiniteType ((G₁).X ⊗ U).hom]
    [LocallyOfFiniteType U.hom] [IsSeparated V.hom] [LocallyOfFiniteType V.hom]
    (π : U ⟶ B) (ρ : V ⟶ D)
    [Stack.IsFppfGTorsor (G := (G₁).X) π] [Stack.IsFppfGTorsor (G := (G₂).X) ρ]
    {IdxU IdxV : Type} (epsU : U ⟶ Over.mk (AffineSpace IdxU S ↘ S))
    (epsV : V ⟶ Over.mk (AffineSpace IdxV S ↘ S)) [IsOpenImmersion epsV.left]
    (x : IdxU ≃ ULift.{0} (Fin 1) × ULift.{0} (Fin (s+1)))
    (y : IdxV ≃ ULift.{0} (Fin 2) × ULift.{0} (Fin (s+1)))
    (u : ComplexPoint U ≃ₜ 𝔼[s]) (v : ComplexPoint V ≃ₜ TorusVectors Bool s)
    (hu : ∀ (z : ComplexPoint U) k, (u z).val k = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
      ((z ≫ epsU).left.appTop (AffineSpace.coord S (x.symm (⟨0⟩, ⟨k⟩)))))
    (hv : ∀ (z : ComplexPoint V) b k, (v z b).val k = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
      ((z ≫ epsV).left.appTop (AffineSpace.coord S (y.symm (⟨finTwoEquiv.symm b⟩, ⟨k⟩)))))
    (au : ∀ (g : 𝟙_ (Over S) ⟶ (G₁).X) (z : ComplexPoint U), u (lift g z ≫ γ[(G₁).X,U]) =
      TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
        (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩ • u z)
    (av : ∀ (g : 𝟙_ (Over S) ⟶ (G₂).X) (z : ComplexPoint V), v (lift g z ≫ γ[(G₂).X,V]) =
      (fun b : Bool => TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
        (ClosedPointAction.baseIso.hom ≫ g) ⟨finTwoEquiv.symm b⟩) • v z)
    (e : TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 2)) ≅
        TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} Bool))
    (he : ∀ (p : (Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℂ)) ⟶
          (TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 2))).X) (i : Bool),
        TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
          (p ≫ e.hom.hom.hom) ⟨i⟩ =
        TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) p
          ⟨finTwoEquiv.symm i⟩)
    (F : 𝔼[s] → TorusVectors Bool s)
    (hF : ∀ z b k, (F z b).val k = (z.val k) ^ (if b then i else j))
    (hact : ∀ (t : ℂˣ) z, F (t • z) = loopCocharacter i j t • F z) :
    ∃ (f : U ⟶ V) (g : B ⟶ D), (∀ z : ComplexPoint U, v (z ≫ f) = F (u z)) ∧
      ((loopTorusCocharacter i j ≫ e.inv).hom.hom ⊗ₘ f) ≫ γ[(G₂).X,V] =
        γ[(G₁).X,U] ≫ f ∧ f ≫ ρ = π ≫ g := by
  let σ := fun a : IdxV => x.symm (⟨0⟩, (y a).2)
  let w := fun a : IdxV => if finTwoEquiv (y a).1.down then i else j
  obtain ⟨f,hf⟩ := positivePowerSection epsV epsU σ w (fun z => v.symm (F (u z))) (by
    intro z a
    obtain ⟨⟨⟨b⟩,⟨k⟩⟩,rfl⟩ := y.symm.surjective a
    simp only [σ,w,Equiv.apply_symm_apply]
    have h := hv (v.symm (F (u z))) (finTwoEquiv b) k
    rw [Homeomorph.apply_symm_apply, hF, hu, Equiv.symm_apply_apply] at h
    exact h.symm)
  have h : ∀ z : ComplexPoint U, v (z ≫ f) = F (u z) := by
    intro z
    rw [hf, Homeomorph.apply_symm_apply]
  have eq := (equivariant_of_complex_points (loopTorusCocharacter i j ≫ e.inv) f (by
    intro g z
    apply v.injective
    rw [← Category.assoc, h, au, av, h, hact]
    exact congrArg (fun a : Bool → ℂˣ => a • F (u z))
      (funext (standardPairCocharacter_points e he i j g)).symm)).symm
  obtain ⟨g,hg,_⟩ := torsor_map_of_equivariant (πU := π) (πV := ρ) eq
  exact ⟨f,g,h,eq,hg⟩

end HodgeAtoms
