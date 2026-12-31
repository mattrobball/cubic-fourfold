module

public import HodgeAtoms.Nodes.«def».cech_to_sheaf_cohomology_comparison
public import TauCeti.CategoryTheory.Abelian.Injective.Resolution.Basic
public import StacksFrontier.Topology.Sheaves.Cohomology.CechToCohomology.DegreeOneComparison
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.connection_class.cech_de_rham.boundary
import StacksFrontier.Algebra.Category.Grp.Products
import TauCeti.Algebra.Category.Grp.Preadditive
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Basic

public section

open CategoryTheory TopologicalSpace Limits HomologicalComplex Opposite

namespace HodgeAtoms

/-- The total boundary criterion on families of global sections, with each
equation imposed only on the relevant intersection. -/
theorem cechDeRham_boundarySections (X : TopCat.{0}) {κ : Type} (U : κ → Opens X)
    {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}}
    (R : InjectiveResolution F) :
    let C := cechComplexFunctor (A := AddCommGrpCat.{0}) U
    let G := ((sheafSections (Opens.grothendieckTopology X)
      AddCommGrpCat.{0}).obj (op ⊤)).mapHomologicalComplex (ComplexShape.up ℕ)
    let P := fun n => (R.cocomplex.X n).obj
    let ρ := fun (n : ℕ) (W : Opens X) => (P n).map (homOfLE (show W ≤ ⊤ from le_top)).op
    ∀ (z : (C.obj F.obj).cycles 2) (y : (G.obj R.cocomplex).cycles 2)
      (a : κ → (P 1).obj (op ⊤)) (b : κ → κ → (P 0).obj (op ⊤)),
    (∀ s : Fin 3 → κ, let W := ∏ᶜ (U ∘ s)
      ρ 0 W (b (s 1) (s 2) - b (s 0) (s 2) + b (s 0) (s 1)) =
      -R.ι₀.hom.app (op W) (Pi.π (fun t : Fin 3 → κ => F.obj.obj (op (∏ᶜ (U ∘ t)))) s
        ((C.obj F.obj).iCycles 2 z))) →
    (∀ s : Fin 2 → κ, let W := ∏ᶜ (U ∘ s)
      ρ 1 W (a (s 1) - a (s 0)) =
        ρ 1 W ((R.cocomplex.d 0 1).hom.app (op ⊤) (b (s 0) (s 1)))) →
    (∀ s : Fin 1 → κ, let W := ∏ᶜ (U ∘ s)
      ρ 2 W ((G.obj R.cocomplex).iCycles 2 y) =
        ρ 2 W ((R.cocomplex.d 1 2).hom.app (op ⊤) (a (s 0)))) →
    homologyMap (restrictionAugmentation X κ U R.cocomplex) 2
      ((G.obj R.cocomplex).homologyπ 2 y) =
    (cechToSheafCohomologyComparison_total_homology_iso X κ U R 2).hom
      (homologyMap (cechResolutionAugmentation κ U F R) (2 : ℤ)
        (((C.obj F.obj).extendHomologyIso ComplexShape.embeddingUpNat
          (j := 2) (j' := (2 : ℤ)) rfl).inv ((C.obj F.obj).homologyπ 2 z))) := by
  intro C G P ρ z y a b hb hm ha
  let D := fun (Q : TopCat.Presheaf AddCommGrpCat.{0} X) (n : ℕ)
    (s : Fin (n+1) → κ) => Q.obj (op (∏ᶜ (U ∘ s)))
  let pack := fun (q n : ℕ) (x : (Fin (n+1) → κ) → (P q).obj (op ⊤)) =>
    (Stacks.AddCommGrpCat.piIsoPi (D (P q) n)).inv (fun s => ρ q (∏ᶜ (U ∘ s)) (x s))
  have hp (q n : ℕ) (x : (Fin (n+1) → κ) → (P q).obj (op ⊤)) (s : Fin (n+1) → κ) :
      Pi.π (D (P q) n) s (pack q n x) = ρ q (∏ᶜ (U ∘ s)) (x s) :=
    ConcreteCategory.congr_hom (Stacks.AddCommGrpCat.piIsoPi_inv_comp_π (D (P q) n) s)
      (fun t => ρ q (∏ᶜ (U ∘ t)) (x t))
  have he (q n : ℕ) (v w : (C.obj (P q)).X n)
      (h : ∀ s, Pi.π (D (P q) n) s v = Pi.π (D (P q) n) s w) : v = w := by
    apply (Stacks.AddCommGrpCat.piIsoPi (D (P q) n)).addCommGroupIsoToAddEquiv.injective
    funext s
    exact (Stacks.AddCommGrpCat.piIsoPi_hom_apply _ v s).trans
      ((h s).trans (Stacks.AddCommGrpCat.piIsoPi_hom_apply _ w s).symm)
  have hd (q n : ℕ) (x : (Fin (n+1) → κ) → (P q).obj (op ⊤)) (s : Fin (n+2) → κ) :
      Pi.π (D (P q) (n+1)) s ((C.obj (P q)).d n (n+1) (pack q n x)) =
      ∑ m : Fin (n+2), (-1 : ℤ) ^ (m : ℕ) • ρ q (∏ᶜ (U ∘ s)) (x (s ∘ m.succAbove)) := by
    refine Eq.trans (AddCommGrpCat.comp_apply _ _ _).symm ?_
    refine (ConcreteCategory.congr_hom
      (TauCeti.CategoryTheory.cechComplexFunctor_obj_d_comp_π U (P q) n s) (pack q n x)).trans ?_
    refine (AddCommGrpCat.sum_apply _ _ _).trans ?_
    refine Finset.sum_congr rfl fun m _ => ?_
    let i := Pi.lift (fun l : Fin (n+1) => Pi.π (U ∘ s) (m.succAbove l))
    apply congrArg (fun z : ↥((P q).obj (op (∏ᶜ (U ∘ s)))) => (-1 : ℤ) ^ (m : ℕ) • z)
    change (Pi.π (D (P q) n) (s ∘ m.succAbove) ≫ (P q).map i.op) (pack q n x) = _
    rw [ConcreteCategory.comp_apply, hp]
    dsimp only [ρ]
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  have hv (q r n : ℕ) (x : (Fin (n+1) → κ) → (P q).obj (op ⊤)) (s : Fin (n+1) → κ) :
      Pi.π (D (P r) n) s ((C.map (R.cocomplex.d q r).hom).f n (pack q n x)) =
        ρ r (∏ᶜ (U ∘ s)) ((R.cocomplex.d q r).hom.app (op ⊤) (x s)) := by
    refine (ConcreteCategory.congr_hom
      (TauCeti.CategoryTheory.cechComplexFunctor_map_f_π U (P q)
        (R.cocomplex.d q r).hom n s) (pack q n x)).trans ?_
    change (R.cocomplex.d q r).hom.app (op (∏ᶜ (U ∘ s)))
      (Pi.π (D (P q) n) s (pack q n x)) = _
    rw [hp]
    exact ConcreteCategory.congr_hom ((R.cocomplex.d q r).hom.naturality
      (homOfLE (show (∏ᶜ (U ∘ s)) ≤ ⊤ from le_top)).op) (x s)
  let u := fun s : Fin 1 → κ => a (s 0)
  let v := fun s : Fin 2 → κ => b (s 0) (s 1)
  refine cechDeRham_boundaryComparison X κ U R z y (pack 1 0 u) (pack 0 1 v) ?_ ?_ ?_
  · apply he 0 2
    intro s
    rw [hd 0 1 v]
    refine Eq.trans ?_ (map_neg (Pi.π (D (P 0) 2) s).hom
      ((C.map R.ι₀.hom).f 2 ((C.obj F.obj).iCycles 2 z))).symm
    have hz := ConcreteCategory.congr_hom
      (TauCeti.CategoryTheory.cechComplexFunctor_map_f_π U F.obj R.ι₀.hom 2 s)
      ((C.obj F.obj).iCycles 2 z)
    refine Eq.trans ?_ (congrArg Neg.neg hz.symm)
    refine Eq.trans ?_ (hb s)
    rw [map_add, map_sub]
    refine (Fin.sum_univ_three (fun m : Fin 3 =>
      (-1 : ℤ) ^ (m : ℕ) • ρ 0 (∏ᶜ (U ∘ s)) (v (s ∘ m.succAbove)))).trans ?_
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul,
      neg_one_smul, neg_sq, one_pow, sub_eq_add_neg]
    rfl
  · apply he 1 1
    intro s
    rw [hd 1 0 u, hv 0 1 1 v]
    refine Eq.trans ?_ (hm s)
    rw [map_sub]
    refine (Fin.sum_univ_two (fun m : Fin 2 =>
      (-1 : ℤ) ^ (m : ℕ) • ρ 1 (∏ᶜ (U ∘ s)) (u (s ∘ m.succAbove)))).trans ?_
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one,
      one_smul, neg_one_smul, sub_eq_add_neg]
    rfl
  · apply he 2 0
    intro s
    rw [hv 1 2 0 u]
    exact (ConcreteCategory.congr_hom
      (Pi.lift_comp_π (f := D (P 2) 0) (fun t => ρ 2 (∏ᶜ (U ∘ t))) s)
      ((G.obj R.cocomplex).iCycles 2 y)).trans (ha s)

end HodgeAtoms
