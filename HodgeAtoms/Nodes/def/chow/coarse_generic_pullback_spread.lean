module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.FunctionField
import StacksFrontier.AlgebraicGeometry.ComponentMultiplicity.Basic

public section

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

namespace HodgeAtoms.Stack

universe u

/-- Spread an element of the residue field at a maximal point `q` of a reduced scheme
`Q` over the generic point of an integral scheme `V`, together with a power equality
`l ^ (p ^ n) = ψ^* k` in residue fields, to a power equality of sections over open
neighbourhoods. The stalk at `q` is a field (`AlgebraicGeometry.isField_stalk_of_isMax`),
so the residue map there is injective and the equality of residues is an equality of
germs in the stalk, which spreads. -/
@[blueprint "coarse_generic_pullback_spread"]
theorem coarseGenericPullback_spread
    {Q V : Scheme.{u}} [AlgebraicGeometry.IsIntegral V] [AlgebraicGeometry.IsReduced Q] (ψ : Q ⟶ V) (q : Q)
    (hqψ : ψ q = genericPoint V) (hmax : IsMax q)
    (l : ↥(Q.residueField q)) (k : ↥(V.residueField (genericPoint V))) (n : ℕ)
    (hlk : l ^ (ringExpChar ↥(V.residueField (genericPoint V)) ^ n) =
      ((ψ.residueFieldMap q).hom.comp (V.residueFieldCongr hqψ).inv.hom) k) :
    ∃ (DQ : Q.Opens) (hqDQ : q ∈ DQ) (VV : V.Opens) (hηVV : genericPoint V ∈ VV)
      (f : Γ(Q, DQ)) (g : Γ(V, VV)) (hψDQ : DQ ≤ ψ ⁻¹ᵁ VV),
      Q.evaluation DQ q hqDQ f = l ∧ V.evaluation VV (genericPoint V) hηVV g = k ∧
      f ^ (ringExpChar ↥(V.residueField (genericPoint V)) ^ n) =
        ψ.appLE VV DQ hψDQ g := by
  classical
  set e : ℕ := ringExpChar ↥(V.residueField (genericPoint V)) ^ n with hedef
  -- The stalk at `q` is a field, so its residue map is injective.
  have hfield : IsField ↥(Q.presheaf.stalk q) :=
    Stacks.AlgebraicGeometry.isField_stalk_of_isMax hmax
  letI : Field ↥(Q.presheaf.stalk q) := hfield.toField
  have hinj : Function.Injective (Q.residue q).hom := RingHom.injective _
  -- Lift `k` to the stalk at `η` and spread the lift to a section `g`.
  obtain ⟨aK, haK⟩ := V.residue_surjective (genericPoint V) k
  obtain ⟨VV, hηVV, g, hg⟩ := TopCat.Presheaf.exists_germ_eq V.presheaf aK
  have hgeval : V.evaluation VV (genericPoint V) hηVV g = k := by
    rw [← Scheme.germ_residue]
    show (V.residue (genericPoint V)) ((V.presheaf.germ VV (genericPoint V) hηVV) g) = k
    rw [hg]
    exact haK
  -- Transport the lift of `k` to the stalk at `ψ q`, then apply the stalk map.
  have hψqVV : ψ q ∈ VV := by rw [hqψ]; exact hηVV
  let aKψ : ↥(V.presheaf.stalk (ψ q)) :=
    (V.presheaf.stalkCongr (Inseparable.of_eq hqψ.symm)).hom aK
  let b : ↥(Q.presheaf.stalk q) := (ψ.stalkMap q) aKψ
  have hgermψ : (V.presheaf.germ VV (ψ q) hψqVV) g = aKψ := by
    have hspec : (ψ q) ⤳ genericPoint V := specializes_of_eq hqψ
    have h1 := CategoryTheory.ConcreteCategory.congr_hom
      (TopCat.Presheaf.germ_stalkSpecializes V.presheaf hηVV hspec) g
    simp only [CategoryTheory.ConcreteCategory.comp_apply] at h1
    rw [hg] at h1
    rw [← h1]
    show (V.presheaf.stalkSpecializes hspec) aK =
      ((V.presheaf.stalkCongr (Inseparable.of_eq hqψ.symm)).hom) aK
    rw [TopCat.Presheaf.stalkCongr_hom]
  have hb : (Q.residue q) b =
      ((ψ.residueFieldMap q).hom.comp (V.residueFieldCongr hqψ).inv.hom) k := by
    have h1 := CategoryTheory.ConcreteCategory.congr_hom
      (Scheme.residue_residueFieldMap ψ q) aKψ
    simp only [CategoryTheory.ConcreteCategory.comp_apply] at h1
    have h2 := CategoryTheory.ConcreteCategory.congr_hom
      (V.residue_residueFieldCongr hqψ.symm) aK
    simp only [CategoryTheory.ConcreteCategory.comp_apply] at h2
    rw [haK] at h2
    show (Q.residue q) ((ψ.stalkMap q) aKψ) =
      (ψ.residueFieldMap q).hom ((V.residueFieldCongr hqψ).inv.hom k)
    rw [← h1, Scheme.residueFieldCongr_inv]
    exact congrArg _ h2.symm
  -- Lift `l` to the stalk at `q`; the two germs are equal since residues are.
  obtain ⟨a, ha⟩ := Q.residue_surjective q l
  have heq : a ^ e = b := by
    apply hinj
    show (Q.residue q) (a ^ e) = (Q.residue q) b
    rw [map_pow, ha, hb]
    exact hlk
  obtain ⟨DQ0, hqDQ0, f0, hf0⟩ := TopCat.Presheaf.exists_germ_eq Q.presheaf a
  -- The germ of the pulled-back section `ψ^* g` at `q` is `b`.
  have happgerm : (Q.presheaf.germ (ψ ⁻¹ᵁ VV) q hψqVV) (ψ.appLE VV _ le_rfl g) = b := by
    rw [ψ.appLE_eq_app]
    have h2 := ψ.germ_stalkMap_apply VV q hψqVV g
    rw [hgermψ] at h2
    exact h2.symm
  -- Equality of the germs of `f0 ^ e` and `ψ^* g` at `q` spreads to a neighbourhood.
  have hgermeq : (Q.presheaf.germ DQ0 q hqDQ0) (f0 ^ e) =
      (Q.presheaf.germ (ψ ⁻¹ᵁ VV) q hψqVV) (ψ.appLE VV _ le_rfl g) := by
    rw [happgerm]
    show ((Q.presheaf.germ DQ0 q hqDQ0).hom) (f0 ^ e) = b
    rw [map_pow, hf0]
    exact heq
  obtain ⟨W, hqW, i1, i2, hW⟩ :=
    TopCat.Presheaf.germ_eq Q.presheaf q hqDQ0 hψqVV (f0 ^ e)
      (ψ.appLE VV _ le_rfl g) hgermeq
  refine ⟨W, hqW, VV, hηVV, Q.presheaf.map i1.op f0, g, i2.le, ?_, hgeval, ?_⟩
  · -- Evaluation of the restricted `f0` at `q`.
    rw [← Scheme.germ_residue]
    show (Q.residue q) ((Q.presheaf.germ W q hqW) (Q.presheaf.map i1.op f0)) = l
    rw [Q.presheaf.germ_res_apply']
    show (Q.residue q) ((Q.presheaf.germ DQ0 q hqDQ0) f0) = l
    rw [hf0]
    exact ha
  · -- The power equality on `W`.
    have hleft : (Q.presheaf.map i1.op f0) ^ e = Q.presheaf.map i1.op (f0 ^ e) := by
      show ((Q.presheaf.map i1.op).hom f0) ^ e = ((Q.presheaf.map i1.op).hom) (f0 ^ e)
      rw [map_pow]
    rw [hleft, hW]
    have h3 := CategoryTheory.ConcreteCategory.congr_hom (ψ.appLE_map le_rfl i2.op) g
    simp only [CategoryTheory.ConcreteCategory.comp_apply] at h3
    exact h3

end HodgeAtoms.Stack
