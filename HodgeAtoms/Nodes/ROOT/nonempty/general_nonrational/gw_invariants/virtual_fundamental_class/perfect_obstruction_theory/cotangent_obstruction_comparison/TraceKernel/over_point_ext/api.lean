module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.factored_generator_exists
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.inverse_augmentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.invertible_square
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Submodule
public section
open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack

universe u
set_option cleanup.letToHave false

set_option backward.isDefEq.respectTransparency false

variable {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  {R A : Sheaf J CommRingCat.{u + 1}} {S T A' P : Sheaf K CommRingCat.{u + 1}}

private theorem traceKernel_over_generating_family_ext
    (Y : SheafOfModules.{u+1} (ringCatSheaf T)) (P : ∀ W, Set (Y.val.obj W))
    (hr : ∀ {W L : Dᵒᵖ} (k : W ⟶ L) (z : Y.val.obj W), z ∈ P W → Y.val.map k z ∈ P L)
    (he : ∀ (M : SheafOfModules.{u+1} (ringCatSheaf T)) (a b : Y ⟶ M),
      (∀ W z, z ∈ P W → (a.val.app W).hom z = (b.val.app W).hom z) → a = b)
    (V : D) {U : SheafOfModules.{u+1} ((ringCatSheaf T).over V)} (x y : Y.over V ⟶ U)
    (h : ∀ (W : (Over V)ᵒᵖ) (z : Y.val.obj (op W.unop.left)), z ∈ P (op W.unop.left) →
      (x.val.app W).hom z = (y.val.app W).hom z) : x = y := by
  let N : Y.val.Submodule := {
    obj := fun W => Submodule.span _ (P W)
    map := by
      intro W L k z hz
      exact (Submodule.span_le.mpr (fun z hz => show z ∈
        Submodule.comap (Y.val.restrictₛₗ k) (Submodule.span _ (P L)) from
          Submodule.subset_span (hr k z hz))) hz }
  let Q := PresheafOfModules.Submodule.sheafify (M := Y) N
  have : Epi Q.ι := by
    constructor
    intro M a b hab
    apply he
    intro W z hz
    have hq : z ∈ Q.obj W :=
      PresheafOfModules.Submodule.le_sheafify (M := Y) N W (Submodule.subset_span hz)
    exact congrArg (fun f => (f.val.app W).hom ⟨z,hq⟩) hab
  have : IsIso Q.ι := isIso_of_mono_of_epi _
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro W
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  have hz : z ∈ Q.obj (op W.unop.left) := by
    have hh := congrArg (fun f => (f.val.app (op W.unop.left)).hom z) (IsIso.inv_hom_id Q.ι)
    let w : Q.obj (op W.unop.left) := (inv Q.ι).val.app (op W.unop.left) z
    have hw : w.val = z := hh
    exact hw ▸ w.property
  obtain ⟨S,hS,hs⟩ := (PresheafOfModules.Submodule.mem_sheafify_iff (M := Y) N).mp hz
  have ht : (Sieve.overEquiv W.unop).symm S ∈ K.over V W.unop := by
    change Sieve.overEquiv W.unop ((Sieve.overEquiv W.unop).symm S) ∈ K _
    rwa [OrderIso.apply_symm_apply]
  refine U.isSheaf.isSeparated _ _ ht _ _ ?_
  intro L k hk
  refine (PresheafOfModules.naturality_apply x.val k.op z).symm.trans
    (Eq.trans ?_ (PresheafOfModules.naturality_apply y.val k.op z))
  exact LinearMap.eqOn_span (f := (x.val.app (op L)).hom) (g := (y.val.app (op L)).hom)
    (fun _ hz => h (op L) _ hz) (hs k.left hk)

/-- On a slice, morphisms out of pulled back differentials agree if they
agree on the point values of the differentials of ring sections. -/
theorem traceKernel_over_point_ext
    [HasSheafify J AddCommGrpCat.{u+1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    (ψ : A ⟶ R) (p : RingedToposMorphism R T) (V : D)
    :
    let Ω := (sheafDifferentialPair ψ).1
    let Y := (modulePullback R T p).obj Ω
    ∀ {U : SheafOfModules.{u+1} ((ringCatSheaf T).over V)} (x y : Y.over V ⟶ U),
      (∀ (W : (Over V)ᵒᵖ) (Z : C)
        (t : (p.geometric.L.obj ((presheafToSheaf J (Type (u+1))).obj
          (yoneda.obj Z))).obj.obj ((Over.forget V).op.obj W))
        (r : R.obj.obj (op Z)),
        let n := modulePullbackPointValue p Ω t ((sheafDifferentialPair ψ).2.d r)
        (x.val.app W).hom n = (y.val.app W).hom n) → x = y := by
  intro Ω Y U x y h
  let P : ∀ W, Set (Y.val.obj W) := fun W => { z : Y.val.obj W |
    ∃ (Z : C) (t : (p.geometric.L.obj ((presheafToSheaf J (Type (u+1))).obj
      (yoneda.obj Z))).obj.obj W) (r : R.obj.obj (op Z)),
      modulePullbackPointValue p Ω t ((sheafDifferentialPair ψ).2.d r) = z }
  refine traceKernel_over_generating_family_ext Y P ?_ ?_ V x y ?_
  · intro W L k z hz
    obtain ⟨Z,t,r,hr⟩ := hz
    rw [← hr]
    exact ⟨Z,_,r,modulePullbackPointValue_restrict p Ω k.unop t _⟩
  · intro M a b hab
    exact traceKernel_modulePullback_differential_ext ψ p M a b
      (fun Z L t r => hab (op L) _ ⟨Z,t,r,rfl⟩)
  · intro W z hz
    obtain ⟨Z,t,r,hr⟩ := hz
    rw [← hr]
    exact h W Z t r

end HodgeAtoms.Stack
