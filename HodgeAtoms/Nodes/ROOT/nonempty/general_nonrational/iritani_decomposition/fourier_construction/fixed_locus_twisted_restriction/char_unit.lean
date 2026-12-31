module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.char_unit_single
import HodgeAtoms.Nodes.«def».chow.edidin_graham_standard_pair_geometry.torus_points

public section

open CategoryTheory AlgebraicGeometry TauCeti HodgeAtoms.Stack
open scoped MonObj

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Over arbitrary test schemes, the first coordinate identifies points
of the one-dimensional split torus with units, and all character units
are its integer powers. -/
theorem bigJFixed_charUnit (k : Type u) [Field k] :
    let σ := ULift.{u} (Fin 1)
    let S := Spec (CommRingCat.of k)
    let T := SplitTorus.groupScheme k σ
    let wt := fun n : ℤ => Finsupp.single (⟨0⟩ : σ) n
    let split := (splitTorusOverSpecIso k σ).symm
    ∀ U : Over S, Function.Bijective (fun g : U ⟶ T.X => charUnit split (wt 1) g) ∧
      ∀ (g : U ⟶ T.X) (n : ℤ), charUnit split (wt n) g = charUnit split (wt 1) g ^ n := by
  intro σ S T wt split
  obtain ⟨χ, hχ, hc⟩ := exists_splitTorusPoints k σ
  let i : σ := ⟨0⟩
  let A := MonoidAlgebra k (SplitTorus.characterGroup σ)
  have hA : T.X.left = Spec (CommRingCat.of A) :=
    DiagonalizableGroup.groupScheme_X_left k (SplitTorus.characterGroup σ)
  obtain ⟨ρ, hρ⟩ := Spec.map_surjective (eqToHom hA.symm ≫ T.X.hom)
  let : Algebra k A := ρ.hom.toAlgebra
  let V := (Spec (CommRingCat.of A)).asOver S
  let e : V ≅ T.X := Over.isoMk (eqToIso hA.symm) hρ.symm
  have hcoord : charUnit split (wt 1) e.hom = χ V e.hom i := by
    apply Units.ext
    rw [hc A]
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of A)).hom).injective
    change (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom (charUnit split (wt 1) e.hom).val = _
    rw [charUnit_affine_field 1 (wt 1) A e.hom,
      SplitTorus.multiplicativeGroupSchemePointsMulEquiv_characterGroupSchemeMap]
    simp [wt, i, V, S]
  have hnat {U : Over S} (g : U ⟶ T.X) (n : ℤ) :
      charUnit split (wt n) g =
        Units.map (g ≫ e.inv).left.appTop.hom.toMonoidHom (charUnit split (wt n) e.hom) := by
    apply Units.ext
    exact (congrArg (fun a => (charUnit split (wt n) a).val) (show g = (g ≫ e.inv) ≫ e.hom by
      rw [Category.assoc, e.inv_hom_id, Category.comp_id])).trans
      (charUnit_comp_val split (wt n) (g ≫ e.inv) e.hom)
  intro U
  constructor
  · have hfun : (fun g : U ⟶ T.X => charUnit split (wt 1) g) = fun g => χ U g i := by
      funext g
      rw [hnat g, hcoord, ← hχ, Category.assoc, e.inv_hom_id, Category.comp_id]
    rw [hfun]
    constructor
    · intro g h he
      apply (χ U).injective
      funext j
      rw [Subsingleton.elim j i]
      exact he
    · intro x
      exact ⟨(χ U).symm (fun _ => x), congrFun ((χ U).apply_symm_apply _) i⟩
  · intro g n
    rw [hnat g n, hnat g 1, charUnit_single_pow (k := k) (R := A) n e.hom, map_zpow]

end HodgeAtoms
