module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_coordinate
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.monomial_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial.api
import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso.api
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
open TauCeti.SheafOfModules (ringCatSheaf)
public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "T(" k "," r ")" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))

local notation "Torus" => T(ℂ,1)
local notation "SpecC" => Spec (CommRingCat.of ℂ)
open MonoidalClosed MonoidalCategory
local notation "wt" => Fin 1 →₀ ℤ
local notation "sc" M:max p:max b:max => Scheme.Modules.globalSectionsSmul M
  ((p).appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ ((b) 0))))

open Opposite


open scoped Classical
set_option warn.classDefReducibility false in
attribute [local instance] _root_.Child1

local notation "Iso₀" => splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))
local notation "ch" => TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)

/-- Pulling a character back along the torus map and evaluating at a
point gives the monomial evaluated at the transported point. -/
theorem bigJFixed_isogeny_monomial
    (z : 𝟙_ (Over SpecC) ⟶ (splitTorusOver SpecC (ULift.{0} (Fin 1))).X)
    (σ : Torus ⟶ Torus) (a b : ULift.{0} (Fin 1) →₀ ℤ)
    (hab : σ ≫ ch a = ch b) :
    let t := ((z ≫ (Iso₀).hom.hom.hom) ≫ σ.hom.hom) ≫ (Iso₀).inv.hom.hom
    t.left.appTop (splitTorusMonomial SpecC (fun i => a ⟨i⟩)) =
      z.left.appTop (splitTorusMonomial SpecC (fun i => b ⟨i⟩)) := by
  let s := z ≫ (Iso₀).hom.hom.hom
  have hz : s ≫ (Iso₀).inv.hom.hom = z := by
    have e : (Iso₀).hom.hom.hom ≫ (Iso₀).inv.hom.hom = 𝟙 _ :=
      congrArg (fun f => f.hom.hom) (Iso₀).hom_inv_id
    unfold s
    rw [Category.assoc, e, Category.comp_id]
  have h := bigJFixed_point_coordinate s b
  rw [hz] at h
  refine (bigJFixed_point_coordinate (s ≫ σ.hom.hom) a).trans (Eq.trans ?_ h.symm)
  have hm : σ.hom.hom ≫ (ch a).hom.hom = (ch b).hom.hom := congrArg (fun f => f.hom.hom) hab
  simp only [s, Category.assoc, hm]

end HodgeAtoms.Stack
