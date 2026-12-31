module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.product_tangent.pullback_square
public import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.product_tangent.pullback_etale
import TauCeti.AlgebraicGeometry.LineBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective

namespace HodgeAtoms

variable (K : Type) [Field K]
local notation "pt" => Spec (CommRingCat.of K)

/-- On an étale product chart of a smooth family the tangent determinant
restricts to the tangent determinant of a fibre over a rational point. -/
theorem verticalProductTangent {X U Z V : Scheme.{0}}
    [X.Over pt] [U.Over pt] [Z.Over pt] [V.Over pt]
    (a : Z ⟶ X) (b : Z ⟶ U) [a.IsOver pt] [b.IsOver pt]
    (hp : IsPullback a b (X ↘ pt) (U ↘ pt))
    (d s : ℕ) [SmoothOfRelativeDimension d (X ↘ pt)]
    [SmoothOfRelativeDimension s (U ↘ pt)]
    [SmoothOfRelativeDimension (d+s) (Z ↘ pt)]
    [SmoothOfRelativeDimension (d+s) (V ↘ pt)]
    (f : Z ⟶ V) [Etale f] (hf : f ≫ (V ↘ pt) = Z ↘ pt)
    (u : pt ⟶ U) (z : X ⟶ Z)
    (ha : z ≫ a = 𝟙 X) (hb : z ≫ b = (X ↘ pt) ≫ u) :
    Nonempty ((InvertibleSheaf.pullback (z ≫ f)).obj
      (tangentDeterminant (R := K) (X := V) (d+s)) ≅
      tangentDeterminant (R := K) (X := X) d) := by
  obtain ⟨e⟩ := tangentDeterminant_pullback_square K a b hp d s
  obtain ⟨g⟩ := tangentDeterminant_pullback_etale K f hf (d+s)
  let L := tangentDeterminant (R := K) (X := X) d
  let D := tangentDeterminant (R := K) (X := U) s
  let : Field (CommRingCat.of K) := inferInstanceAs (Field K)
  obtain ⟨tr⟩ := (InvertibleSheaf.nonempty_iso_trivial_iff_free
    ((InvertibleSheaf.pullback u).obj D)).mpr (Module.Free.of_divisionRing (CommRingCat.of K) _)
  have h₁ : Nonempty ((InvertibleSheaf.pullback (z ≫ a)).obj L ≅ L) := by
    rw [ha]
    exact ⟨(InvertibleSheaf.pullbackId _).app L⟩
  have h₂ : Nonempty ((InvertibleSheaf.pullback (z ≫ b)).obj D ≅ InvertibleSheaf.trivial X) := by
    rw [hb]
    exact ⟨((InvertibleSheaf.pullbackComp (X ↘ pt) u).app D).symm ≪≫
      (InvertibleSheaf.pullback (X ↘ pt)).mapIso tr ≪≫ InvertibleSheaf.pullbackTrivialIso _⟩
  obtain ⟨i⟩ := h₁
  obtain ⟨j⟩ := h₂
  exact ⟨((InvertibleSheaf.pullbackComp z f).app _).symm ≪≫
    (InvertibleSheaf.pullback z).mapIso (g.symm ≪≫ e) ≪≫
    InvertibleSheaf.pullbackTensorProductIso z _ _ ≪≫
    InvertibleSheaf.tensorProductCongrLeft ((InvertibleSheaf.pullbackComp z a).app L ≪≫ i) ≪≫
    InvertibleSheaf.tensorProductCongrRight ((InvertibleSheaf.pullbackComp z b).app D ≪≫ j) ≪≫
    InvertibleSheaf.tensorTrivialRightIso L⟩

end HodgeAtoms
