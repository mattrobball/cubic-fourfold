module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUpSequence.Restrict
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality

public section

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry

/-- Intersection of two closed subschemes, seen from either side.

For closed immersions `a : A → W` and `b : B → W` with kernel ideal
sheaves `S` and `E`, the inverse image of `E` along `a` composed with `a`
into `W`, and a closed immersion `j : C → B` with kernel the inverse image
of `S` along `b` composed with `b` into `W`, have the same kernel ideal
sheaf, namely `S ⊔ E`.  Hence the two inclusions of the intersection into
`W` are identified by an isomorphism `eD` over `W`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.deformation_exceptional_bundle.intersection_comparison"]
theorem HodgeAtoms.deformation_exceptional_bundle_intersection_comparison
    {W A B C : Scheme.{0}}
    (a : A ⟶ W) (b : B ⟶ W) [IsClosedImmersion a] [IsClosedImmersion b]
    (S E : W.IdealSheafData) (ha : a.ker = S) (hb : b.ker = E)
    (j : C ⟶ B) [IsClosedImmersion j] (hj : j.ker = S.comap b) :
    ((E.comap a).subschemeι ≫ a).ker = (j ≫ b).ker ∧
      ∃ eD : (E.comap a).subscheme ≅ C,
        eD.hom ≫ j ≫ b = (E.comap a).subschemeι ≫ a := by
  have hSbot_a : S.comap a = ⊥ := by
    rw [← ha]
    exact Scheme.Hom.comap_ker_self a
  have hEbot_b : E.comap b = ⊥ := by
    rw [← hb]
    exact Scheme.Hom.comap_ker_self b
  have hcomap_a : (S ⊔ E).comap a = E.comap a := by
    rw [Scheme.IdealSheafData.comap_sup, hSbot_a, bot_sup_eq]
  have hcomap_b : (S ⊔ E).comap b = S.comap b := by
    rw [Scheme.IdealSheafData.comap_sup, hEbot_b, sup_bot_eq]
  have hmap_a : ((S ⊔ E).comap a).map a = S ⊔ E :=
    map_comap_of_ker_le a (S ⊔ E) (by rw [ha]; exact le_sup_left)
  have hmap_b : ((S ⊔ E).comap b).map b = S ⊔ E :=
    map_comap_of_ker_le b (S ⊔ E) (by rw [hb]; exact le_sup_right)
  have hleft : ((E.comap a).subschemeι ≫ a).ker = S ⊔ E := by
    calc ((E.comap a).subschemeι ≫ a).ker
        = (E.comap a).map a := rfl
      _ = ((S ⊔ E).comap a).map a := by rw [hcomap_a]
      _ = S ⊔ E := hmap_a
  have hright : (j ≫ b).ker = S ⊔ E := by
    calc (j ≫ b).ker
        = j.ker.map b := Scheme.Hom.ker_comp j b
      _ = (S.comap b).map b := by rw [hj]
      _ = ((S ⊔ E).comap b).map b := by rw [hcomap_b]
      _ = S ⊔ E := hmap_b
  have hker : ((E.comap a).subschemeι ≫ a).ker = (j ≫ b).ker := by
    rw [hleft, hright]
  have hker' : (j ≫ b).ker = ((E.comap a).subschemeι ≫ a).ker := hker.symm
  have hiso : IsIso (IsClosedImmersion.lift (j ≫ b)
      ((E.comap a).subschemeι ≫ a) hker'.le) :=
    IsClosedImmersion.isIso_lift (j ≫ b) ((E.comap a).subschemeι ≫ a) hker'
  let eD : (E.comap a).subscheme ≅ C :=
    asIso (IsClosedImmersion.lift (j ≫ b) ((E.comap a).subschemeι ≫ a) hker'.le)
  have hfac := IsClosedImmersion.lift_fac (j ≫ b)
    ((E.comap a).subschemeι ≫ a) hker'.le
  refine ⟨hker, eD, ?_⟩
  exact hfac
