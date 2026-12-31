module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_exceptional_proj
public import HodgeAtoms.Nodes.«def».projective_bundle_hyperplane_line_bundle
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Hironaka.Scheme.BlowUp.Defs
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.ordinary_exceptional_hyperplane_identity.required_data
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.CategoryTheory.EquivalenceRelation

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

/-- The exceptional divisor is the projective bundle of lines in the normal bundle, over the
center, and the dual of the restriction of `O(D)` is the pullback of the relative hyperplane line
bundle `O(1)`. -/
@[blueprint "exceptional_power_basis_hyperplane_comparison.fiber_power_nonzero.exceptional_line_identification"]
theorem exceptional_line_identification
    {X : Scheme.{0}} (I : X.IdealSheafData)
    (fX : X ⟶ Spec (.of ℂ)) (fZ : I.subscheme ⟶ Spec (.of ℂ))
    (hcompat : I.subschemeι ≫ fX = fZ)
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth fX] [IsProjective fX] [Smooth fZ]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (hCart : I.exceptionalDivisor.IsEffectiveCartier)
    (hN : Scheme.Modules.isFiniteLocallyFree I.subscheme
      (SheafOfModules.dual (Scheme.Hom.conormal I.subschemeι).obj : I.subscheme.Modules))
    (hRank : ∀ z : I.subscheme, ∃ U : I.subscheme.Opens, z ∈ U ∧
      Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj
        (SheafOfModules.dual (Scheme.Hom.conormal I.subschemeι).obj : I.subscheme.Modules) ≅
          SheafOfModules.free (Fin r))) :
    let N : I.subscheme.Modules := SheafOfModules.dual (Scheme.Hom.conormal I.subschemeι).obj
    let P := projectiveBundleOfLines I.subscheme N hN r (by omega) (fun z => by
      obtain ⟨U, hzU, hIso⟩ := hRank z
      exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)
    ∃ e : I.exceptionalDivisor.subscheme ≅ P.1.left,
      e.hom ≫ P.1.hom = (HodgeAtoms.masterExceptionalProj (Over.mk fX) I).left ∧
      Nonempty (((InvertibleSheaf.pullback e.hom).obj P.2).obj ≅
        (InvertibleSheaf.dual ((InvertibleSheaf.pullback I.exceptionalDivisor.subschemeι).obj
          (InvertibleSheaf.dual hCart.toInvertibleSheaf))).obj) := by
  obtain ⟨hCart', hj, -, hIqc, hC, eK, -, e, -, -, -, eB, -, hN', -, hDD, φ, -, hφπ, -, qI, -,
    α, -, β, -⟩ := ordinary_exceptional_hyperplane_required_data I fX fZ hcompat r hr hcodim
  intro N P
  refine ⟨e ≪≫ φ, hφπ, ?_⟩
  let OD := InvertibleSheaf.dual hCart.toInvertibleSheaf
  let q := Stack.schemeTautologicalLine (Stack.dualQuasicoherent
    (⟨SheafOfModules.dual (Scheme.Hom.conormal I.subschemeι).obj, hN⟩ :
      FiniteLocallyFreeSheaf I.subscheme))
  have hβ : LineBundleClass.mk
        ((InvertibleSheaf.pullback I.exceptionalDivisor.subschemeι).obj OD) =
      LineBundleClass.mk ((InvertibleSheaf.pullback (e.hom ≫ φ.hom)).obj q) :=
    (congrArg (fun k => LineBundleClass.mk ((InvertibleSheaf.pullback k).obj OD)) hj.symm).trans
      (LineBundleClass.mk_eq_mk_iff.2 ⟨(SheafOfModules.isInvertible _).ι.mapIso β⟩)
  have key : ∀ {S T : Scheme.{0}} (f : S ⟶ T) (L : InvertibleSheaf T),
      LineBundleClass.mk ((InvertibleSheaf.pullback f).obj (InvertibleSheaf.dual L)) =
        (LineBundleClass.mk ((InvertibleSheaf.pullback f).obj L))⁻¹ := by
    intro S T f L
    rw [← LineBundleClass.pullback_mk, ← LineBundleClass.inv_mk, LineBundleClass.pullback_inv,
      LineBundleClass.pullback_mk]
  refine LineBundleClass.mk_eq_mk_iff.1 ?_
  exact (key (e.hom ≫ φ.hom) q).trans
    ((congrArg (fun a => a⁻¹) hβ.symm).trans (LineBundleClass.inv_mk _))

end HodgeAtoms
