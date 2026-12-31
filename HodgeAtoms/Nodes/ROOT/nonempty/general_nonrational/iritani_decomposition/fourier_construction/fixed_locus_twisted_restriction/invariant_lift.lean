module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Category
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_power
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.torus_root
import Mathlib.Analysis.Complex.Polynomial.Basic

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped MonObj
namespace HodgeAtoms

/-- A component-preserving automorphism preserves the closure of
every open, hence the complementary open of each separating cut. -/
theorem bigJFixed_open_power {X : Scheme.{0}} (e : X ≅ X)
    (he : ∀ Z ∈ irreducibleComponents X, e.hom '' Z = Z)
    (U : X.Opens) : e.hom ⁻¹' closure (U : Set X) = closure (U : Set X) := by
  have maps (f : X ⟶ X) (hf : ∀ Z ∈ irreducibleComponents X, Set.MapsTo f Z Z) :
      Set.MapsTo f (closure (U : Set X)) (closure (U : Set X)) := by
    refine Set.MapsTo.closure_left ?_ f.continuous isClosed_closure
    intro x hx
    apply closure_mono (Set.inter_subset_right (s := irreducibleComponent x))
    exact subset_closure_inter_of_isPreirreducible_of_isOpen
      isIrreducible_irreducibleComponent.2 U.isOpen ⟨x,mem_irreducibleComponent,hx⟩
      (hf _ (irreducibleComponent_mem_irreducibleComponents x) mem_irreducibleComponent)
  have inv : ∀ Z ∈ irreducibleComponents X, Set.MapsTo e.inv Z Z := by
    intro Z hZ x hx
    obtain ⟨z,hz,rfl⟩ := (show x ∈ e.hom '' Z by rwa [he Z hZ])
    rw [← Scheme.Hom.comp_apply,e.hom_inv_id]
    exact hz
  apply Set.Subset.antisymm
  · intro x hx
    have h := maps e.inv inv (show e.hom x ∈ closure (U : Set X) from hx)
    rw [← Scheme.Hom.comp_apply,e.hom_inv_id] at h
    exact h
  exact maps e.hom (fun Z hZ => Set.mapsTo_iff_image_subset.mpr (he Z hZ).le)

local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "T" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1)))

/-- Divisibility allows a torsion lift preserving all closures of opens
on a noetherian family, with no change of the target label. -/
theorem bigJFixed_invariant_lift {B V : Scheme.{0}} {q : V ⟶ B} {n : ℕ}
    (F : PrestableMap q n) [IsNoetherian F.curve.total]
    (A : (Over.mk (𝟙 S) ⟶ T) →* End V)
    (lift : ∀ g, IsOfFinOrder g → ∃ e : F.curve ≅ F.curve,
      IsOfFinOrder (End.of e.hom.hom) ∧ e.hom.hom ≫ F.map = F.map ≫ (A g).asHom)
    (g : Over.mk (𝟙 S) ⟶ T) (hg : IsOfFinOrder g) :
    ∃ e : F.curve ≅ F.curve, IsOfFinOrder (End.of e.hom.hom) ∧
      e.hom.hom ≫ F.map = F.map ≫ (A g).asHom ∧
      ∀ U : F.curve.total.Opens, e.hom.hom ⁻¹' closure (U : Set _) = closure (U : Set _) := by
  obtain ⟨N,hN,comp⟩ := bigJFixed_component_power (X := F.curve.total)
  obtain ⟨h,hh,he⟩ := bigJFixed_torus_root g hg N hN
  obtain ⟨φ,ht,hφ⟩ := lift h hh
  let C := F.curve
  let e := Aut.of φ
  let P : Aut C →* Aut C.total := {
    toFun := fun a => Aut.of (asIso a.asIso.hom.hom)
    map_one' := by apply Aut.ext; apply Iso.ext; rfl
    map_mul' := by intro a b; apply Aut.ext; apply Iso.ext; rfl }
  let Q : Aut C →* End C.total := {
    toFun := fun a => End.of a.asIso.hom.hom
    map_one' := rfl
    map_mul' := fun _ _ => rfl }
  refine ⟨(e ^ N).asIso,?_,?_,?_⟩
  · change IsOfFinOrder (Q (e ^ N))
    rw [map_pow]
    exact ht.pow
  · have power (i : ℕ) : (e ^ i).asIso.hom.hom ≫ F.map = F.map ≫ (A (h ^ i)).asHom := by
      induction i with
      | zero =>
        rw [pow_zero,pow_zero,map_one,End.one_asHom,Category.comp_id]
        exact Category.id_comp _
      | succ i ih =>
        rw [pow_succ' e,pow_succ' h,map_mul,End.mul_asHom]
        change ((e ^ i).asIso.hom.hom ≫ φ.hom.hom) ≫ _ = _
        rw [Category.assoc,hφ,← Category.assoc,ih,Category.assoc]
    rw [← he]
    exact power _
  · have c := comp (P e) 1
    rw [Nat.mul_one,← map_pow] at c
    exact bigJFixed_open_power (P (e ^ N)).asIso c
end HodgeAtoms
