module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_j_function
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.dressed_j_function
import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.dressed_unit_exists
import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.dressed_tangent
import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.tangent_images

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj BigOperators

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

open scoped Classical in
/-- The unit input gives one equivariant J-function with simultaneous Fourier images. -/
theorem exists_masterEquivariantJFunction_with_images
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    {N : ℕ} (frame : MasterEquivariantFrame X I g N) (one : Fin N)
    (hone : frame.basis one = 1) :
    ∃ f bx bt cz,
      MasterFourierDressedSeries X I g N frame.basis frame.degree
        (fun d m => if d = 0 ∧ m = 0 then Finsupp.single (one, 0) (1 : Polynomial ℂ)
          else 0) f ∧
      MasterEquivariantJFunction X I g frame f ∧
      MasterFourierImages X I r hr codimension g ((Fin N ×ₗ ℕ) →₀ ℕ) f bx bt cz := by
  obtain ⟨f, hf⟩ := exists_masterFourierDressedSeries_unit X I r hr codimension g N
    frame.basis frame.degree frame.homogeneous one hone
  have ht := masterFourierDressedSeries_masterBorelTangentCoefficient X I g N
    frame.basis frame.degree one hone frame.homogeneous _ f hf
  obtain ⟨bx, bt, cz, hi⟩ := exists_masterFourierImages_of_tangent X I r hr codimension g
    ((Fin N ×ₗ ℕ) →₀ ℕ) f ht
  exact ⟨f, bx, bt, cz, hf, masterEquivariantJFunction_of_dressed X I g frame one hone f hf, hi⟩

end HodgeAtoms
