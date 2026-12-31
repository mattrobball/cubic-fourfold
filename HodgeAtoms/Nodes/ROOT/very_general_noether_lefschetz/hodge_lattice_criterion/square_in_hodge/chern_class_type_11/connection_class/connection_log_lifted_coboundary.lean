module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.connection_class.connection_log_holomorphic
public import Other.AlgebraicTopology.Sheaf.MapOfLocalStalks
public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.Sites.Whiskering
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Basic
import TauCeti.Algebra.Category.Grp.Preadditive
import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Basic
import StacksFrontier.Algebra.Category.Grp.Products

public section

open CategoryTheory Limits Opposite TopologicalSpace
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The normalized logarithm cochain `f / (2πi)`, as a degree-one Čech cochain of the additive
sheaf of holomorphic functions, has Čech differential equal pointwise on every triple overlap
to the integer stalk of the lifted cocycle. -/
@[blueprint "connection_log_lifted_coboundary"]
theorem connectionLogLiftedCoboundary {n : ℕ} (Y : Type) [TopologicalSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [ChartedSpace (Fin n → ℂ) Y]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y]
    {ι : Type} (Z : VectorBundleCore ℂ Y ℂ ι)
    (hZ : Z.IsContMDiff 𝓘(ℂ, Fin n → ℂ) ω)
    {κ : Type} (U : κ → Opens (TopCat.of Y)) (r : κ → ι)
    (hU : IsOpenCover U)
    (hr : ∀ j, (U j : Set Y) ⊆ Z.baseSet (r j))
    (f : κ → κ → Y → ℂ)
    (z : ((cechComplexFunctor U).obj
      (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)).obj).cycles 2)
    (hexp : ∀ j k, ∀ y ∈ U j ⊓ U k,
      Complex.exp (f j k y) = Z.coordChange (r j) (r k) y (1 : ℂ))
    (hcont : ∀ j k, ContinuousOn (f j k) ((U j ⊓ U k : Opens Y) : Set Y))
    (hcocycle : ∀ s : Fin 3 → κ, let W := ∏ᶜ (U ∘ s)
      ∀ (y : Y) (hy : y ∈ W),
        let X := TopCat.of Y
        let F := TopCat.Sheaf.const X (AddCommGrpCat.of ℤ)
        let zₛ := Pi.π (fun a : Fin 3 → κ ↦ F.obj.obj (op (∏ᶜ (U ∘ a)))) s
          (((cechComplexFunctor U).obj F.obj).iCycles 2 z)
        let m : ℤ :=
          (TopCat.Sheaf.constantSheafStalkIso (X := X) (AddCommGrpCat.of ℤ) y).inv
            (TopCat.Presheaf.germ F.obj W y hy zₛ)
        f (s 1) (s 2) y - f (s 0) (s 2) y + f (s 0) (s 1) y =
          (2 * Real.pi * Complex.I) * (m : ℂ)) :
    let Oadd : Sheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat :=
      (sheafCompose (Opens.grothendieckTopology (TopCat.of Y))
        (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)).obj
        (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y)
    ∃ h₁ : ↑(((cechComplexFunctor U).obj Oadd.obj).X 1),
      (∀ (a : Fin 2 → κ) (x : (∏ᶜ (U ∘ a) : Opens (TopCat.of Y))),
        let σ : (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y).obj.obj
            (op (∏ᶜ (U ∘ a))) :=
          show _ from
            Pi.π (fun a : Fin 2 → κ ↦ Oadd.obj.obj (op (∏ᶜ (U ∘ a)))) a h₁
        σ x = f (a 0) (a 1) x.1 / (2 * Real.pi * Complex.I)) ∧
      ∀ (s : Fin 3 → κ), let W := ∏ᶜ (U ∘ s)
        ∀ (y : Y) (hy : y ∈ W),
          let X := TopCat.of Y
          let F := TopCat.Sheaf.const X (AddCommGrpCat.of ℤ)
          let zₛ := Pi.π (fun a : Fin 3 → κ ↦ F.obj.obj (op (∏ᶜ (U ∘ a)))) s
            (((cechComplexFunctor U).obj F.obj).iCycles 2 z)
          let m : ℤ :=
            (TopCat.Sheaf.constantSheafStalkIso (X := X) (AddCommGrpCat.of ℤ) y).inv
              (TopCat.Presheaf.germ F.obj W y hy zₛ)
          let σL : (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y).obj.obj
              (op W) :=
            show _ from
              Pi.π (fun a : Fin 3 → κ ↦ Oadd.obj.obj (op (∏ᶜ (U ∘ a)))) s
                ((((cechComplexFunctor U).obj Oadd.obj).d 1 2) h₁)
          σL ⟨y, hy⟩ = (m : ℂ) := by
  classical
  let Oadd : Sheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat :=
    (sheafCompose (Opens.grothendieckTopology (TopCat.of Y))
      (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)).obj
      (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y)
  have hτ : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have hprod : ∀ {k : ℕ} (a : Fin k → κ),
      (∏ᶜ (U ∘ a) : Opens (TopCat.of Y)) = ⨅ i, U (a i) :=
    fun a => le_antisymm (le_iInf fun i => (Pi.π (U ∘ a) i).le)
      (Pi.lift (fun i => homOfLE (iInf_le _ i))).le
  have hmem : ∀ {k : ℕ} (a : Fin k → κ) (y : Y),
      y ∈ ∏ᶜ (U ∘ a) ↔ ∀ i, y ∈ U (a i) := by
    intro k a y
    rw [hprod a]
    constructor
    · intro hy i
      exact iInf_le (fun i => U (a i)) i hy
    · intro h
      rw [← SetLike.mem_coe, TopologicalSpace.Opens.coe_iInf]
      exact Set.mem_iInter.mpr h
  have hsec_ex : ∀ a : Fin 2 → κ,
      ∃ σ : (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y).obj.obj
          (op (∏ᶜ (U ∘ a))),
        ∀ x : (∏ᶜ (U ∘ a) : Opens (TopCat.of Y)),
          σ x = f (a 0) (a 1) x.1 / (2 * Real.pi * Complex.I) := by
    intro a
    have hSsub : ((∏ᶜ (U ∘ a) : Opens (TopCat.of Y)) : Set Y) ⊆
        Z.baseSet (r (a 0)) ∩ Z.baseSet (r (a 1)) := by
      intro y hy
      exact ⟨hr _ ((hmem a y).mp hy 0), hr _ ((hmem a y).mp hy 1)⟩
    have hsubpair : ((∏ᶜ (U ∘ a) : Opens (TopCat.of Y)) : Set Y) ⊆
        ((U (a 0) ⊓ U (a 1) : Opens (TopCat.of Y)) : Set Y) := by
      intro y hy
      exact ⟨(hmem a y).mp hy 0, (hmem a y).mp hy 1⟩
    have hhol := connectionLogHolomorphic Y Z hZ (r (a 0)) (r (a 1))
      (((∏ᶜ (U ∘ a) : Opens (TopCat.of Y))) : Set Y)
      (∏ᶜ (U ∘ a)).2 hSsub (f (a 0) (a 1))
      ((hcont (a 0) (a 1)).mono hsubpair)
      (fun y hy => hexp (a 0) (a 1) y ⟨(hmem a y).mp hy 0, (hmem a y).mp hy 1⟩)
    have hdiff : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) ω
        (fun x : (∏ᶜ (U ∘ a) : Opens (TopCat.of Y)) =>
          f (a 0) (a 1) x.1 / (2 * Real.pi * Complex.I)) := by
      intro x
      exact (ContMDiffAt.comp x (hhol x.1 x.2)
        contMDiff_subtypeVal.contMDiffAt).div_const (2 * Real.pi * Complex.I)
    refine ⟨TauCeti.holomorphicStructureSheaf.ofContMDiff _ hdiff, fun x => ?_⟩
    rw [TauCeti.holomorphicStructureSheaf.ofContMDiff_apply]
  choose sec hsec using hsec_ex
  let G1 : (Fin 2 → κ) → AddCommGrpCat := fun a => Oadd.obj.obj (op (∏ᶜ (U ∘ a)))
  let secs : (a : Fin 2 → κ) → ↑(G1 a) := fun a => sec a
  let h₁ : ↑(((cechComplexFunctor U).obj Oadd.obj).X 1) :=
    (Stacks.AddCommGrpCat.piIsoPi G1).inv secs
  have hh₁π : ∀ a : Fin 2 → κ, (Pi.π G1 a).hom h₁ = secs a := by
    intro a
    dsimp only [h₁]
    rw [← Stacks.AddCommGrpCat.piIsoPi_hom_apply]
    exact congrArg (fun g : (b : Fin 2 → κ) → ↑(G1 b) => g a)
      (CategoryTheory.Iso.inv_hom_id_apply (Stacks.AddCommGrpCat.piIsoPi G1) secs)
  have hmapeval : ∀ {V W : Opens (TopCat.of Y)} (φ : V ⟶ W)
      (σ : Oadd.obj.obj (op W)) (x : V),
      let σ' : (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y).obj.obj (op V) :=
        show _ from Oadd.obj.map φ.op σ
      let σ'' : (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y).obj.obj (op W) :=
        show _ from σ
      σ' x = σ'' (Opens.inclusion (leOfHom φ) x) := by
    intro V W φ σ x
    exact TauCeti.holomorphicStructureSheaf.map_apply φ.op
      (show (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y).obj.obj (op W) from σ) x
  refine ⟨h₁, ?_, ?_⟩
  · intro a x
    have hπ :
        (Pi.π (fun a : Fin 2 → κ => Oadd.obj.obj (op (∏ᶜ (U ∘ a)))) a).hom h₁ =
          secs a := hh₁π a
    have hσ :
        (show (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y).obj.obj
          (op (∏ᶜ (U ∘ a))) from
          Pi.π (fun a : Fin 2 → κ ↦ Oadd.obj.obj (op (∏ᶜ (U ∘ a)))) a h₁) =
        (show (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y).obj.obj
          (op (∏ᶜ (U ∘ a))) from secs a) := hπ
    rw [hσ]
    exact hsec a x
  · intro s W y hy X F zₛ m σL
    have hcy' : f (s 1) (s 2) y - f (s 0) (s 2) y + f (s 0) (s 1) y =
        (2 * Real.pi * Complex.I) * (m : ℂ) := hcocycle s y hy
    have hL : σL ⟨y, hy⟩ =
        f (s 1) (s 2) y / (2 * Real.pi * Complex.I) -
          f (s 0) (s 2) y / (2 * Real.pi * Complex.I) +
          f (s 0) (s 1) y / (2 * Real.pi * Complex.I) := by
      let P := Oadd.obj
      let π2 := fun a : Fin 2 → κ => P.obj (op (∏ᶜ (U ∘ a)))
      let π3 := fun a : Fin 3 → κ => P.obj (op (∏ᶜ (U ∘ a)))
      have hdπ :
          ((cechComplexFunctor U).obj P).d 1 2 ≫ Pi.π π3 s =
            ∑ j : Fin 3, (-1 : ℤ) ^ (j : ℕ) •
              (Pi.π π2 (s ∘ j.succAbove) ≫
                P.map (Pi.lift (fun x => Pi.π (fun j => U (s j)) (j.succAbove x))).op) :=
        TauCeti.CategoryTheory.cechComplexFunctor_obj_d_comp_π U P 1 s
      have happ :
          (Pi.π π3 s).hom ((((cechComplexFunctor U).obj P).d 1 2).hom h₁) =
            (∑ j : Fin 3, (-1 : ℤ) ^ (j : ℕ) •
              (Pi.π π2 (s ∘ j.succAbove) ≫
                P.map (Pi.lift (fun x => Pi.π (fun j => U (s j)) (j.succAbove x))).op)).hom
              h₁ := by
        trans ((((cechComplexFunctor U).obj P).d 1 2 ≫ Pi.π π3 s).hom h₁)
        · exact (CategoryTheory.ConcreteCategory.comp_apply _ _ _).symm
        · exact CategoryTheory.ConcreteCategory.congr_hom hdπ h₁
      have hev := congrArg
        (fun σ : (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y).obj.obj
          (op (∏ᶜ (U ∘ s))) => σ ⟨y, hy⟩)
        (show
            (show (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y).obj.obj
              (op (∏ᶜ (U ∘ s))) from
              (Pi.π π3 s).hom ((((cechComplexFunctor U).obj P).d 1 2).hom h₁)) =
            (show (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y).obj.obj
              (op (∏ᶜ (U ∘ s))) from
              (∑ j : Fin 3, (-1 : ℤ) ^ (j : ℕ) •
                (Pi.π π2 (s ∘ j.succAbove) ≫
                  P.map (Pi.lift (fun x => Pi.π (fun j => U (s j))
                    (j.succAbove x))).op)).hom h₁) from happ)
      have hface (j : Fin 3) :
          (show (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y).obj.obj
              (op (∏ᶜ (U ∘ s))) from
            (Pi.π π2 (s ∘ j.succAbove) ≫
                P.map (Pi.lift (fun x => Pi.π (fun j => U (s j)) (j.succAbove x))).op).hom
              h₁) ⟨y, hy⟩ =
            f ((s ∘ j.succAbove) 0) ((s ∘ j.succAbove) 1) y /
              (2 * Real.pi * Complex.I) := by
        let φ := Pi.lift (fun x => Pi.π (fun j => U (s j)) (j.succAbove x))
        have hcomp :
            (Pi.π π2 (s ∘ j.succAbove) ≫ P.map φ.op).hom h₁ =
              P.map φ.op (secs (s ∘ j.succAbove)) := by
          rw [CategoryTheory.ConcreteCategory.comp_apply, hh₁π]
        have hσ :
            (show (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y).obj.obj
              (op (∏ᶜ (U ∘ s))) from
              (Pi.π π2 (s ∘ j.succAbove) ≫ P.map φ.op).hom h₁) =
            (show (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y).obj.obj
              (op (∏ᶜ (U ∘ s))) from P.map φ.op (secs (s ∘ j.succAbove))) := hcomp
        rw [hσ]
        have hme := hmapeval φ (secs (s ∘ j.succAbove)) ⟨y, hy⟩
        refine hme.trans ?_
        exact hsec (s ∘ j.succAbove)
          (Opens.inclusion (leOfHom φ) ⟨y, hy⟩)
      let morph (j : Fin 3) :=
        Pi.π π2 (s ∘ j.succAbove) ≫
          P.map (Pi.lift (fun x => Pi.π (fun j => U (s j)) (j.succAbove x))).op
      have hsumEval :
          (show (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y).obj.obj
              (op (∏ᶜ (U ∘ s))) from
            (∑ j : Fin 3, (-1 : ℤ) ^ (j : ℕ) • morph j).hom h₁) ⟨y, hy⟩ =
            f ((s ∘ (0 : Fin 3).succAbove) 0) ((s ∘ (0 : Fin 3).succAbove) 1) y /
                (2 * Real.pi * Complex.I) -
              f ((s ∘ (1 : Fin 3).succAbove) 0) ((s ∘ (1 : Fin 3).succAbove) 1) y /
                (2 * Real.pi * Complex.I) +
              f ((s ∘ (2 : Fin 3).succAbove) 0) ((s ∘ (2 : Fin 3).succAbove) 1) y /
                (2 * Real.pi * Complex.I) := by
        have hz0 : ((-1 : ℤ) ^ ((0 : Fin 3) : ℕ) : ℤ) = 1 := by decide
        have hz1 : ((-1 : ℤ) ^ ((1 : Fin 3) : ℕ) : ℤ) = -1 := by decide
        have hz2 : ((-1 : ℤ) ^ ((2 : Fin 3) : ℕ) : ℤ) = 1 := by decide
        rw [AddCommGrpCat.sum_apply]
        simp only [Fin.sum_univ_three, AddCommGrpCat.hom_zsmul, AddMonoidHom.zsmul_apply,
          hz0, hz1, hz2, one_zsmul, neg_zsmul]
        have hadd (a b :
            (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y).obj.obj
              (op (∏ᶜ (U ∘ s)))) :
            (a + b) ⟨y, hy⟩ = a ⟨y, hy⟩ + b ⟨y, hy⟩ := by
          simp
        have hneg (a :
            (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y).obj.obj
              (op (∏ᶜ (U ∘ s)))) :
            (-a) ⟨y, hy⟩ = -a ⟨y, hy⟩ := by
          simp
        let v0 : (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y).obj.obj
            (op (∏ᶜ (U ∘ s))) := show _ from (morph 0).hom h₁
        let v1 : (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y).obj.obj
            (op (∏ᶜ (U ∘ s))) := show _ from (morph 1).hom h₁
        let v2 : (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y).obj.obj
            (op (∏ᶜ (U ∘ s))) := show _ from (morph 2).hom h₁
        change (v0 + -v1 + v2) ⟨y, hy⟩ = _
        rw [hadd, hadd, hneg, hface 0, hface 1, hface 2]
        ring
      calc σL ⟨y, hy⟩ = _ := hev
        _ = (show (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y).obj.obj
              (op (∏ᶜ (U ∘ s))) from
            (∑ j : Fin 3, (-1 : ℤ) ^ (j : ℕ) • morph j).hom h₁) ⟨y, hy⟩ := rfl
        _ = f ((s ∘ (0 : Fin 3).succAbove) 0) ((s ∘ (0 : Fin 3).succAbove) 1) y /
                (2 * Real.pi * Complex.I) -
              f ((s ∘ (1 : Fin 3).succAbove) 0) ((s ∘ (1 : Fin 3).succAbove) 1) y /
                (2 * Real.pi * Complex.I) +
              f ((s ∘ (2 : Fin 3).succAbove) 0) ((s ∘ (2 : Fin 3).succAbove) 1) y /
                (2 * Real.pi * Complex.I) := hsumEval
        _ = f (s 1) (s 2) y / (2 * Real.pi * Complex.I) -
              f (s 0) (s 2) y / (2 * Real.pi * Complex.I) +
              f (s 0) (s 1) y / (2 * Real.pi * Complex.I) := by
            have h00 : (0 : Fin 3).succAbove (0 : Fin 2) = 1 := by decide
            have h01 : (0 : Fin 3).succAbove (1 : Fin 2) = 2 := by decide
            have h10 : (1 : Fin 3).succAbove (0 : Fin 2) = 0 := by decide
            have h11 : (1 : Fin 3).succAbove (1 : Fin 2) = 2 := by decide
            have h20 : (2 : Fin 3).succAbove (0 : Fin 2) = 0 := by decide
            have h21 : (2 : Fin 3).succAbove (1 : Fin 2) = 1 := by decide
            simp only [Function.comp_apply, h00, h01, h10, h11, h20, h21]
    rw [hL]
    have hdiv : f (s 1) (s 2) y / (2 * Real.pi * Complex.I) -
          f (s 0) (s 2) y / (2 * Real.pi * Complex.I) +
          f (s 0) (s 1) y / (2 * Real.pi * Complex.I) =
        (f (s 1) (s 2) y - f (s 0) (s 2) y + f (s 0) (s 1) y) /
          (2 * Real.pi * Complex.I) := by ring
    rw [hdiv, hcy']
    exact mul_div_cancel_left₀ (m : ℂ) hτ

end HodgeAtoms
