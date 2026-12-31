module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximation
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology
import all HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology

public noncomputable section

open CategoryTheory AlgebraicTopology.Singular

namespace HodgeAtoms

/-- A graph on finite models with one identity block is split by coordinate
projection, hence injective on homology with arbitrary commutative coefficients. -/
theorem torusGraph_homology_injective (R : Type) [CommRing R]
    (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [MulAction (Bool → ℂˣ) Y]
    (s : ℕ) (b : Bool) (h : ∀ (t : Bool → ℂˣ) (y : Y), t • y = t b • y)
    (F : Units.nonZeroSubMul ℂ (Fin (s+1) → ℂ) → TorusVectors Bool s)
    (hb : ∀ v, F v b = v)
    (g : borelApproximation Y s ⟶ torusBorelApproximation Bool Y s)
    (hg : ∀ v y, g.hom (TauCeti.BalancedProduct.mk ℂˣ v y) =
      TauCeti.BalancedProduct.mk (Bool → ℂˣ) (F v) y) :
    ∀ q, Function.Injective (homologyMap R q g) := by
  let p : torusBorelApproximation Bool Y s ⟶ borelApproximation Y s :=
    TopCat.ofHom
      { toFun := Quotient.lift
          (fun u : TorusVectors Bool s × Y => TauCeti.BalancedProduct.mk ℂˣ (u.1 b) u.2) (by
            rintro ⟨a,y⟩ ⟨c,z⟩ ⟨t,ht⟩
            obtain rfl : t • c = a := congrArg Prod.fst ht
            obtain rfl : t • z = y := congrArg Prod.snd ht
            change TauCeti.BalancedProduct.mk ℂˣ (t b • c b) (t • z) =
              TauCeti.BalancedProduct.mk ℂˣ (c b) z
            rw [h, TauCeti.BalancedProduct.mk_smul_left, inv_smul_smul])
        continuous_toFun := Continuous.quotient_lift
          (continuous_quotient_mk'.comp
            (((continuous_apply b).comp continuous_fst).prodMk continuous_snd)) _ }
  have hp : g ≫ p = 𝟙 _ := by
    ext u
    induction u using TauCeti.BalancedProduct.ind with
    | h v y =>
      change p.hom (g.hom (TauCeti.BalancedProduct.mk ℂˣ v y)) = TauCeti.BalancedProduct.mk ℂˣ v y
      rw [hg]
      exact congrArg (fun w => TauCeti.BalancedProduct.mk ℂˣ w y) (hb v)
  intro q
  apply Function.LeftInverse.injective (g := homologyMap R q p)
  intro x
  change ((homologyMap R q p).comp (homologyMap R q g)) x = x
  rw [← homologyMap_comp, hp, homologyMap_id, LinearMap.id_apply]

end HodgeAtoms
