module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.Modules.Pullback.ResidueField
public import TauCeti.AlgebraicGeometry.VectorBundle.Stalk
public import TauCeti.AlgebraicGeometry.Cohomology.AffinePushforward
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
import Mathlib.LinearAlgebra.Dimension.Constructions

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- Constant rank of the direct image of a line bundle on a prestable family, given finite local
freeness, base-change isomorphisms to residue-field fibres, and fibrewise H⁰ dimensions. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.genus_zero_pushforward_constant_rank"]
theorem genusZero_pushforward_isConstantRank
    {X S : Scheme.{u}} (π : X ⟶ S) [PrestableFamily π]
    (L : InvertibleSheaf X) (e : ℕ)
    (hFfree : Scheme.Modules.isFiniteLocallyFree _
      ((Scheme.Modules.pushforward π).obj L.obj))
    (hbc : ∀ (T : Scheme.{u}) (g : T ⟶ S),
      IsIso ((Scheme.Modules.pushforwardBaseChange
        (CommSq.mk (pullback.condition (f := π) (g := g)))).app L.obj))
    (hFinrank : ∀ (s : S),
      letI : (π.fiber s).Over (Spec (.of ↥(S.residueField s))) :=
        ⟨π.fiberToSpecResidueField s⟩
      Module.finrank ↥(S.residueField s)
        (Scheme.Modules.Cohomology
          ((Scheme.Modules.pullback (π.fiberι s)).obj L.obj) 0) = e + 1) :
    FiniteLocallyFreeSheaf.isConstantRank S (e + 1) ⟨_, hFfree⟩ := by
  haveI : ((Scheme.Modules.pushforward π).obj L.obj).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_of_isFiniteLocallyFree _ hFfree
  rw [FiniteLocallyFreeSheaf.isConstantRank_iff]
  intro s
  letI : (π.fiber s).Over (Spec (.of ↥(S.residueField s))) :=
    ⟨π.fiberToSpecResidueField s⟩
  haveI : Module.Free (S.presheaf.stalk s)
      (((Scheme.Modules.pushforward π).obj L.obj).presheaf.stalk s) :=
    FiniteLocallyFreeSheaf.free_stalk (⟨_, hFfree⟩ : FiniteLocallyFreeSheaf S) s
  haveI := hbc (Spec (S.residueField s)) (S.fromSpecResidueField s)
  have h1 := (FiniteLocallyFreeSheaf.finrank_stalk
    (⟨_, hFfree⟩ : FiniteLocallyFreeSheaf S) s).symm
  have h2 := (Module.finrank_baseChange (R := ↥(S.residueField s))
    (S := ↥(S.presheaf.stalk s))
    (M' := (((Scheme.Modules.pushforward π).obj L.obj).presheaf.stalk s))).symm
  have h3 := (Scheme.Modules.residueFieldPullbackSectionsEquiv s
    ((Scheme.Modules.pushforward π).obj L.obj)).finrank_eq
  have hΓ : Module.finrank ↥(S.residueField s)
        Γ(((Scheme.Modules.pullback (S.fromSpecResidueField s)).obj
          ((Scheme.Modules.pushforward π).obj L.obj)), ⊤)
      = @Module.finrank ↥(S.residueField s)
          Γ(((Scheme.Modules.pullback (S.fromSpecResidueField s)).obj
            ((Scheme.Modules.pushforward π).obj L.obj)), ⊤) _ _
          (Scheme.Modules.globalSectionsBaseModule ↥(S.residueField s)
            (Spec (S.residueField s))
            (((Scheme.Modules.pullback (S.fromSpecResidueField s)).obj
              ((Scheme.Modules.pushforward π).obj L.obj)))) := by
    congr 1
    refine Module.ext' _ _ ?_
    intro r x
    have hbase : Scheme.Modules.baseRingToGlobalSections ↥(S.residueField s)
        (Spec (S.residueField s)) r = (Scheme.ΓSpecIso (S.residueField s)).inv r := by
      simp [AlgebraicGeometry.specOverSpec_over, Scheme.ΓSpecIso_inv]
    rw [Scheme.Modules.smul_Spec_def,
      show (⊤ : (Spec (S.residueField s)).Opens).leTop.op = 𝟙 (Opposite.op ⊤) from
        Subsingleton.elim _ _]
    simp only [(Spec (S.residueField s)).presheaf.map_id,
      CategoryTheory.ConcreteCategory.id_apply]
    rw [Scheme.Modules.base_smul_globalSections, hbase]
  have h4 := (Scheme.Modules.finrank_cohomology_zero_eq_finrank_globalSections
    ↥(S.residueField s)
    (((Scheme.Modules.pullback (S.fromSpecResidueField s)).obj
      ((Scheme.Modules.pushforward π).obj L.obj)))).symm
  have h5 := Scheme.Modules.finrank_cohomology_congr ↥(S.residueField s)
    (asIso ((Scheme.Modules.pushforwardBaseChange
      (CommSq.mk (pullback.condition (f := π) (g := S.fromSpecResidueField s)))).app
        L.obj)) 0
  haveI : (π.fiberToSpecResidueField s).IsOver (Spec (.of ↥(S.residueField s))) := ⟨by
    show π.fiberToSpecResidueField s ≫
        (Spec (.of ↥(S.residueField s)) ↘ Spec (.of ↥(S.residueField s))) =
      π.fiberToSpecResidueField s
    rw [AlgebraicGeometry.specOverSpec_over]
    simp only [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
    exact CategoryTheory.Category.comp_id _⟩
  have h6 := ((π.fiberToSpecResidueField s).cohomologyZeroPushforwardBaseLinearEquiv
    (R := ↥(S.residueField s))
    (((Scheme.Modules.pullback (π.fiberι s)).obj L.obj))).finrank_eq
  have h7 := hFinrank s
  exact h1.trans (h2.trans (h3.trans (hΓ.trans (h4.trans (h5.trans (h6.trans h7))))))

end HodgeAtoms
