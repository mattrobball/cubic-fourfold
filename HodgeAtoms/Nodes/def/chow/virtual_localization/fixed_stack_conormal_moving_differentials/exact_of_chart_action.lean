module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_differential
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.affine_scheme_conormal_diff
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_maps
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.exact_right.chart_exact
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.chart_sections_equiv
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.exact_of_torus_action

/-!
# Exactness of the conormal differential on a chart, from the algebra of the torus action
-/

public section

open CategoryTheory Opposite Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

/-- The pullback to the source chart of the differential of a function on the target chart. -/
local notation "sec(" i "; " hX ", " hF "; " t "; " c ", " b ")" =>
  dmEvaluateDirectImage i hX hF _ (dmSectionPairPoint i hX hF (RelativeDifferentialChart.square c))
    (((dmModulePullbackAdj i hX hF).unit.app (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism t (schemeStack_isDeligneMumford _) hX).structureMap).1).val.app
        (op (SchemeChartEtaleObjectData.object (RelativeDifferentialChart.target c)))
      ((sheafDifferentialPair
        (inducedEtaleRingedToposMorphism t (schemeStack_isDeligneMumford _) hX).structureMap).2.d
          (dmChartFunction (RelativeDifferentialChart.target c) b)))

/-- The scheme of a chart, over the base. -/
local notation "Chart(" W ", " b ")" => Over.mk (schemeChartToBase W b)

/-- A linear map moves along an additive equivalence which is linear over a map of scalars. -/
theorem exists_linearMap_of_addEquiv {A R M N : Type*} [Semiring A] [Semiring R] [AddCommMonoid M]
    [AddCommMonoid N] [Module R M] [Module A N] (g : A → R) (e : M ≃+ N)
    (he : ∀ (a : A) (x : M), e (g a • x) = a • e x) (q : M →ₗ[R] M) :
    ∃ P : N →ₗ[A] N, ∀ x, P (e x) = e (q x) := by
  refine ⟨{ toFun := fun y => e (q (e.symm y)), map_add' := by simp, map_smul' := fun a y => ?_ },
    fun x => by simp⟩
  have h : e.symm (a • y) = g a • e.symm y := by
    apply e.injective
    rw [he, e.apply_symm_apply, e.apply_symm_apply]
  rw [h, map_smul, he, RingHom.id_apply]

open scoped Classical in
/-- Let the split torus act on the affine target of a Cartesian chart of a closed immersion `i`, fix
the source of the chart, and suppose that every fixed point near the source factors through it. Let
`q` and `p` be compatible endomorphisms of the conormal module and of the restricted differentials,
where `p` is the projector to the trivial character on the differentials of semi-invariant functions.
Then over the source of the chart `q` is zero, the conormal differential is injective and its image
contains the kernel of `p`. -/
theorem conormal_exact_of_chartAction (r : ℕ) {R : Type u} [CommRing R]
    {F X : StackInGroupoids.{u}}
    (toBaseX : StackInGroupoids.Hom X (schemeStack (Spec (CommRingCat.of R))))
    (i : StackInGroupoids.Hom F X) (hi : Stack.IsClosedImmersion i)
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (c : RelativeDifferentialChart (f := i) (hX := hF) (hY := hX))
    (hc : IsDmCartesianChart c) (hAff : IsAffine c.target.U)
    (M : ModObj (splitTorusOver (Spec (CommRingCat.of R)) (ULift.{u} (Fin r))).X
      Chart(c.target, toBaseX))
    (hfix : let G := splitTorusOver (Spec (CommRingCat.of R)) (ULift.{u} (Fin r))
      let U := Over.mk (c.schemeMap ≫ schemeChartToBase c.target toBaseX)
      let incl : U ⟶ Chart(c.target, toBaseX) := Over.homMk c.schemeMap rfl
      (G.X ◁ incl) ≫ γ[G.X, Chart(c.target, toBaseX)] = snd G.X U ≫ incl)
    (hfactor : let G := splitTorusOver (Spec (CommRingCat.of R)) (ULift.{u} (Fin r))
      ∀ (T : Over (Spec (CommRingCat.of R))) (x : T ⟶ Chart(c.target, toBaseX)),
        (G.X ◁ x) ≫ γ[G.X, Chart(c.target, toBaseX)] = snd G.X T ≫ x →
        Set.range x.left ⊆ Set.range c.schemeMap →
        ∃ g : T.left ⟶ c.source.U, g ≫ c.schemeMap = x.left)
    (q : dmConormalModule i hX hF ⟶ dmConormalModule i hX hF)
    (p : (dmModulePullback i hX hF).obj (dmBaseDifferentials hX toBaseX) ⟶
      (dmModulePullback i hX hF).obj (dmBaseDifferentials hX toBaseX))
    (hpq : dmConormalDifferential hF hX (schemeStack_isDeligneMumford _) i toBaseX ≫ p =
      q ≫ dmConormalDifferential hF hX (schemeStack_isDeligneMumford _) i toBaseX)
    (hp : let G := splitTorusOver (Spec (CommRingCat.of R)) (ULift.{u} (Fin r))
      ∀ (b : Γ(c.target.U, ⊤)) (ψ : TauCeti.SplitTorus.characterGroup (Fin r)),
        (Scheme.Γ.map (γ[G.X, Chart(c.target, toBaseX)]).left.op) b =
          (Scheme.Γ.map (fst G.X Chart(c.target, toBaseX)).left.op)
              (splitTorusMonomial (Spec (CommRingCat.of R)) ψ) *
            (Scheme.Γ.map (snd G.X Chart(c.target, toBaseX)).left.op) b →
        p.val.app (op c.source.object) sec(i; hX, hF; toBaseX; c, b) =
          if ψ = 1 then sec(i; hX, hF; toBaseX; c, b) else 0) :
    (∀ s : (dmConormalModule i hX hF).val.obj (op c.source.object),
      q.val.app (op c.source.object) s = 0) ∧
    Function.Injective ((dmConormalDifferential hF hX (schemeStack_isDeligneMumford _) i
      toBaseX).val.app (op c.source.object)) ∧
    ∀ t : ((dmModulePullback i hX hF).obj (dmBaseDifferentials hX toBaseX)).val.obj
        (op c.source.object), p.val.app (op c.source.object) t = 0 →
      ∃ s : (dmConormalModule i hX hF).val.obj (op c.source.object),
        (dmConormalDifferential hF hX (schemeStack_isDeligneMumford _) i toBaseX).val.app
          (op c.source.object) s = t := by
  have : IsClosedImmersion c.schemeMap :=
    (isClosedImmersion_dmCartesianChart (hF := hF) (hX := hX) hi).2 c hc
  let _ : c.target.U.Over (Spec (CommRingCat.of R)) := ⟨schemeChartToBase c.target toBaseX⟩
  obtain ⟨eC, eM, hC, hM, hd, hb⟩ := exists_chart_sections_equiv toBaseX i hi hF hX c hc rfl
  obtain ⟨P_C, hP_C⟩ := exists_linearMap_of_addEquiv _ eC hC (q.val.app (op c.source.object)).hom
  obtain ⟨P_M, hP_M⟩ := exists_linearMap_of_addEquiv _ eM hM (p.val.app (op c.source.object)).hom
  have hAff' : IsAffine (Chart(c.target, toBaseX)).left := hAff
  have key := ordinaryConormalDifferential_exact_of_torusAction r Chart(c.target, toBaseX) rfl
    c.schemeMap hfix hfactor P_C P_M (fun b ψ h => by
      have h2 := hp b ψ h
      refine (congrArg P_M (hb b).symm).trans ((hP_M _).trans ?_)
      refine (congrArg eM h2).trans ?_
      by_cases hψ : ψ = 1
      · exact (congrArg eM (ite_eq_left hψ)).trans ((hb b).trans (ite_eq_left hψ).symm)
      · exact (congrArg eM (ite_eq_right hψ)).trans ((map_zero eM).trans (ite_eq_right hψ).symm)) (fun x => by
      obtain ⟨s, rfl⟩ := eC.surjective x
      have h3 := congrArg (fun k => k.val.app (op c.source.object) s) hpq
      refine (congrArg _ (hP_C s)).trans ((hd _).symm.trans ?_)
      refine (congrArg eM h3.symm).trans ((hP_M _).symm.trans (congrArg P_M (hd s))))
  obtain ⟨h0, hinj, hex⟩ := key
  refine ⟨fun s => ?_, fun s t hst => ?_, fun t ht => ?_⟩
  · apply eC.injective
    refine (hP_C s).symm.trans ?_
    rw [h0, map_zero]
    rfl
  · apply eC.injective
    apply hinj
    exact (hd s).symm.trans ((congrArg eM hst).trans (hd t))
  · obtain ⟨x, hx⟩ := hex (eM t) ((hP_M t).trans ((congrArg eM ht).trans (map_zero eM)))
    obtain ⟨s, rfl⟩ := eC.surjective x
    exact ⟨s, eM.injective ((hd s).trans hx)⟩

end HodgeAtoms
