module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy_product
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy_geometry
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy_geometry.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.line_coordinate
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy_geometry.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.line_coordinate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy_product.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.marked_fibre
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import all HodgeAtoms.Nodes.«def».stack_layer.scheme_stack

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {K : Type} [Field K]

theorem lineCoord_exists_map {V : Scheme} (str : V ⟶ Spec (CommRingCat.of K)) (t : Γ(V, ⊤)) :
    ∃ φ : V ⟶ arrowHomotopyA1 K,
      (Scheme.Γ.map φ.op) arrowHomotopyCoordinateSection = t ∧
        φ ≫ arrowHomotopyA1Struct K = str := by
  let alg : K →+* Γ(V, ⊤) :=
    ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ Scheme.Γ.map str.op).hom
  let ev : MvPolynomial (Fin 1) K →+* Γ(V, ⊤) :=
    MvPolynomial.eval₂Hom alg (fun _ => t)
  let φ : V ⟶ arrowHomotopyA1 K :=
    ΓSpec.adjunction.homEquiv V (Opposite.op (CommRingCat.of (MvPolynomial (Fin 1) K)))
      (CommRingCat.ofHom ev).op
  have happ := AlgebraicGeometry.ΓSpec_adjunction_homEquiv_eq (X := V)
    (B := CommRingCat.of (MvPolynomial (Fin 1) K)) (CommRingCat.ofHom ev)
  have hcoord : (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin 1) K))).hom
      arrowHomotopyCoordinateSection = MvPolynomial.X 0 :=
    ConcreteCategory.congr_hom (Scheme.ΓSpecIso _).inv_hom_id _
  refine ⟨φ, ?_, ?_⟩
  · have h1 : (Scheme.Γ.map φ.op) arrowHomotopyCoordinateSection =
        ev (MvPolynomial.X 0) := by
      calc (Scheme.Γ.map φ.op) arrowHomotopyCoordinateSection
          = (CommRingCat.ofHom ev)
              ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin 1) K))).hom
                arrowHomotopyCoordinateSection) :=
            ConcreteCategory.congr_hom happ arrowHomotopyCoordinateSection
        _ = ev (MvPolynomial.X 0) := by rw [hcoord, CommRingCat.ofHom_apply]
    rw [h1]
    simp [ev]
  · apply AlgebraicGeometry.ext_to_Spec
    ext r
    simp only [ConcreteCategory.comp_apply]
    have hcomp : ∀ {A B C : Scheme} (f : A ⟶ B) (g : B ⟶ C) (s : Γ(C, ⊤)),
        (Scheme.Γ.map (f ≫ g).op) s = (Scheme.Γ.map f.op) ((Scheme.Γ.map g.op) s) := by
      intro A B C f g s
      simp [op_comp]
    have hstruct : (Scheme.Γ.map (arrowHomotopyA1Struct K).op)
        ((Scheme.ΓSpecIso (CommRingCat.of K)).inv r) =
        (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin 1) K))).inv
          (MvPolynomial.C r) := by
      have h := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
        (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin 1) K)))) r
      simp only [ConcreteCategory.comp_apply, CommRingCat.ofHom_apply,
        MvPolynomial.algebraMap_eq] at h
      exact h.symm
    have hφ : (Scheme.Γ.map φ.op)
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin 1) K))).inv
          (MvPolynomial.C r)) = alg r := by
      have hinv : ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin 1) K))).hom)
          ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin 1) K))).inv
            (MvPolynomial.C r)) = MvPolynomial.C r := by
        have h := ConcreteCategory.congr_hom
          (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin 1) K))).inv_hom_id
          (MvPolynomial.C r)
        simpa using h
      calc (Scheme.Γ.map φ.op)
            ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin 1) K))).inv
              (MvPolynomial.C r))
          = (CommRingCat.ofHom ev)
              ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin 1) K))).hom
                ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin 1) K))).inv
                  (MvPolynomial.C r))) :=
            ConcreteCategory.congr_hom happ _
        _ = ev (MvPolynomial.C r) := by rw [hinv, CommRingCat.ofHom_apply]
        _ = alg r := by simp [ev]
    calc (Scheme.Γ.map (φ ≫ arrowHomotopyA1Struct K).op)
          ((Scheme.ΓSpecIso (CommRingCat.of K)).inv r)
        = (Scheme.Γ.map φ.op) ((Scheme.Γ.map (arrowHomotopyA1Struct K).op)
            ((Scheme.ΓSpecIso (CommRingCat.of K)).inv r)) :=
          hcomp φ (arrowHomotopyA1Struct K) _
      _ = alg r := by rw [hstruct, hφ]
      _ = (Scheme.Γ.map str.op) ((Scheme.ΓSpecIso (CommRingCat.of K)).inv r) := rfl

theorem lineCoord_eq_map {V W : Scheme} (b : V ⟶ W) (ψ : V ⟶ arrowHomotopyA1 K)
    (φ : W ⟶ arrowHomotopyA1 K)
    (hstr : ψ ≫ arrowHomotopyA1Struct K = (b ≫ φ) ≫ arrowHomotopyA1Struct K)
    (hτ : (Scheme.Γ.map ψ.op) arrowHomotopyCoordinateSection =
      (Scheme.Γ.map b.op) ((Scheme.Γ.map φ.op) arrowHomotopyCoordinateSection)) :
    ψ = b ≫ φ := by
  have hcomp : ∀ {A B C : Scheme} (f : A ⟶ B) (g : B ⟶ C) (s : Γ(C, ⊤)),
      (Scheme.Γ.map (f ≫ g).op) s = (Scheme.Γ.map f.op) ((Scheme.Γ.map g.op) s) := by
    intro A B C f g s
    simp [op_comp]
  have hcoord : (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin 1) K))).hom
      arrowHomotopyCoordinateSection = MvPolynomial.X 0 :=
    ConcreteCategory.congr_hom (Scheme.ΓSpecIso _).inv_hom_id _
  have hFG : ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin 1) K))).inv ≫
        Scheme.Γ.map ψ.op).hom =
      ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin 1) K))).inv ≫
        Scheme.Γ.map (b ≫ φ).op).hom := by
    have hX0 : ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin 1) K))).inv ≫
          Scheme.Γ.map ψ.op).hom (MvPolynomial.X 0) =
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin 1) K))).inv ≫
          Scheme.Γ.map (b ≫ φ).op).hom (MvPolynomial.X 0) := by
      have hi : ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin 1) K))).inv)
            (MvPolynomial.X 0) = arrowHomotopyCoordinateSection := rfl
      simp only [CommRingCat.hom_comp, RingHom.comp_apply]
      change (Scheme.Γ.map ψ.op)
          (((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin 1) K))).inv)
            (MvPolynomial.X 0)) =
        (Scheme.Γ.map (b ≫ φ).op)
          (((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin 1) K))).inv)
            (MvPolynomial.X 0))
      rw [hi, hτ, hcomp]
    have hC : ∀ a : K,
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin 1) K))).inv ≫
          Scheme.Γ.map ψ.op).hom (MvPolynomial.C a) =
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin 1) K))).inv ≫
          Scheme.Γ.map (b ≫ φ).op).hom (MvPolynomial.C a) := by
      intro a
      have hstruct : (Scheme.Γ.map (arrowHomotopyA1Struct K).op)
          ((Scheme.ΓSpecIso (CommRingCat.of K)).inv a) =
          ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin 1) K))).inv)
            (MvPolynomial.C a) := by
        have h := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
          (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin 1) K)))) a
        simp only [ConcreteCategory.comp_apply, CommRingCat.ofHom_apply,
          MvPolynomial.algebraMap_eq] at h
        exact h.symm
      simp only [CommRingCat.hom_comp, RingHom.comp_apply]
      change (Scheme.Γ.map ψ.op)
          (((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin 1) K))).inv)
            (MvPolynomial.C a)) =
        (Scheme.Γ.map (b ≫ φ).op)
          (((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin 1) K))).inv)
            (MvPolynomial.C a))
      rw [← hstruct, ← hcomp, ← hcomp, hstr]
    apply MvPolynomial.ringHom_ext hC
    intro i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    exact hX0
  exact AlgebraicGeometry.ext_to_Spec (ConcreteCategory.hom_ext_iff.mpr
    (fun x => DFunLike.congr_fun hFG x))

theorem lineCoord_pt0 (w : (arrowHomotopyPtStack (K := K)).X.toSchPseudofunctor.CoGrothendieck) :
    (((map ((arrowHomotopyPt0A1Stack (K := K)).left.vcomp
      (eqToHom (congrArg StackInGroupoids.toSchPseudofunctor
        arrowHomotopyA1Stack_X)))).obj w).fiber.down.as) =
      (((map (eqToHom (congrArg StackInGroupoids.toSchPseudofunctor
        arrowHomotopyPtStack_X))).obj w).fiber.down.as) ≫
        arrowHomotopyPt0A1 (K := K) :=
  Discrete.eq_of_hom (show Discrete.mk _ ⟶ Discrete.mk _ from
    ((((arrowHomotopyPt0A1Stack (K := K)).left.vcomp
      (eqToHom (congrArg StackInGroupoids.toSchPseudofunctor
        arrowHomotopyA1Stack_X))).app ⟨Opposite.op w.base⟩).toFunctor.map (𝟙 _)))

theorem lineCoord_pt1 (w : (arrowHomotopyPtStack (K := K)).X.toSchPseudofunctor.CoGrothendieck) :
    (((map ((arrowHomotopyPt1A1Stack (K := K)).left.vcomp
      (eqToHom (congrArg StackInGroupoids.toSchPseudofunctor
        arrowHomotopyA1Stack_X)))).obj w).fiber.down.as) =
      (((map (eqToHom (congrArg StackInGroupoids.toSchPseudofunctor
        arrowHomotopyPtStack_X))).obj w).fiber.down.as) ≫
        arrowHomotopyPt1A1 (K := K) :=
  Discrete.eq_of_hom (show Discrete.mk _ ⟶ Discrete.mk _ from
    ((((arrowHomotopyPt1A1Stack (K := K)).left.vcomp
      (eqToHom (congrArg StackInGroupoids.toSchPseudofunctor
        arrowHomotopyA1Stack_X))).app ⟨Opposite.op w.base⟩).toFunctor.map (𝟙 _)))

theorem lineCoord_toBase {W : StackInGroupoids.{0}}
    (snd : StackInGroupoids.Hom W (arrowHomotopyA1Stack (K := K)).X)
    (w : W.toSchPseudofunctor.CoGrothendieck) :
    (((map (snd.vcomp (eqToHom (congrArg StackInGroupoids.toSchPseudofunctor
      arrowHomotopyA1Stack_X)))).obj w).fiber.down.as) ≫
        arrowHomotopyA1Struct K =
      (((map (arrowHomotopyA1Stack (K := K)).toBase).obj ((map snd).obj w)).fiber.down.as) :=
  Discrete.eq_of_hom (show Discrete.mk _ ⟶ Discrete.mk _ from
    (((arrowHomotopyA1Stack (K := K)).toBase.app ⟨Opposite.op w.base⟩).toFunctor.map (𝟙 _)))

theorem lineCoord_exists_point {Y : StackOver (Spec (CommRingCat.of K))}
    (y : Y.X.toSchPseudofunctor.CoGrothendieck) (φ : y.base ⟶ arrowHomotopyA1 K)
    (hφ : φ ≫ arrowHomotopyA1Struct K =
      (((map Y.toBase).obj y).fiber.down.as)) :
    ∃ (x : (arrowHomotopyProdA1 (K := K) Y).X.toSchPseudofunctor.obj ⟨Opposite.op y.base⟩)
      (a : y ⟶ (map (arrowHomotopyProdFst (K := K) Y).left).obj ⟨y.base, x⟩),
      a.base = 𝟙 y.base ∧
        (((map ((arrowHomotopyProdSnd (K := K) Y).left.vcomp
          (eqToHom (congrArg StackInGroupoids.toSchPseudofunctor
            arrowHomotopyA1Stack_X)))).obj ⟨y.base, x⟩).fiber.down.as) = φ := by
  obtain ⟨N, hN, hex, -⟩ :=
    (arrowHomotopyProd_isTwoCartesian (K := K) Y).exists_vertical_fibre_lifts
  obtain ⟨e, he⟩ := exists_schemeStack_arrow
    (((map Y.toBase).obj y).fiber.down.as)
    (φ ≫ arrowHomotopyA1Struct K) (𝟙 y.base) ((Category.id_comp _).trans hφ)
  obtain ⟨x, a, b, ha, hb, -⟩ := hex y
    (show ULift.{1} (Discrete (y.base ⟶ arrowHomotopyA1 K)) from
      ULift.up (Discrete.mk φ)) e he
  refine ⟨x, a, ha, ?_⟩
  have h := schemeStack_arrow_base
    ((Pseudofunctor.CoGrothendieck.map
      (eqToHom (congrArg StackInGroupoids.toSchPseudofunctor
        arrowHomotopyA1Stack_X))).map b)
  have hb' : ((Pseudofunctor.CoGrothendieck.map
      (eqToHom (congrArg StackInGroupoids.toSchPseudofunctor
        arrowHomotopyA1Stack_X))).map b).base = 𝟙 y.base := hb
  rw [hb'] at h
  exact (Category.id_comp _).symm.trans h

theorem lineCoord_a1_arrow_ext
    {x y : (arrowHomotopyA1Stack (K := K)).X.toSchPseudofunctor.CoGrothendieck}
    (f g : x ⟶ y) (h : f.base = g.base) : f = g := by
  have hF : ∀ {a b : (arrowHomotopyA1Stack (K := K)).X.toSchPseudofunctor.obj
        ⟨Opposite.op x.base⟩} {φ ψ : a ⟶ b},
      (((eqToHom (congrArg StackInGroupoids.toSchPseudofunctor
          arrowHomotopyA1Stack_X)).app ⟨Opposite.op x.base⟩).toFunctor.map φ =
        ((eqToHom (congrArg StackInGroupoids.toSchPseudofunctor
          arrowHomotopyA1Stack_X)).app ⟨Opposite.op x.base⟩).toFunctor.map ψ) →
      φ = ψ := by
    intro a b φ ψ hφ
    have h2 := congrArg
      (((eqToHom (congrArg StackInGroupoids.toSchPseudofunctor
        arrowHomotopyA1Stack_X).symm).app ⟨Opposite.op x.base⟩).toFunctor.map) hφ
    exact h2
  apply Pseudofunctor.CoGrothendieck.Hom.ext _ _ h
  apply hF
  exact Subsingleton.elim (show ((((eqToHom
    (congrArg StackInGroupoids.toSchPseudofunctor
      arrowHomotopyA1Stack_X)).app ⟨Opposite.op x.base⟩).toFunctor.obj x.fiber).down ⟶
    (((eqToHom (congrArg StackInGroupoids.toSchPseudofunctor
      arrowHomotopyA1Stack_X)).app ⟨Opposite.op x.base⟩).toFunctor.obj
      ((arrowHomotopyA1Stack.X.toSchPseudofunctor.map f.base.op.toLoc).toFunctor.obj
        y.fiber)).down) from
    (((eqToHom (congrArg StackInGroupoids.toSchPseudofunctor
      arrowHomotopyA1Stack_X)).app ⟨Opposite.op x.base⟩).toFunctor.map f.fiber)) _

theorem lineCoord_a1_arrow_exists
    {x y : (arrowHomotopyA1Stack (K := K)).X.toSchPseudofunctor.CoGrothendieck}
    (b : x.base ⟶ y.base)
    (h : (((map (eqToHom (congrArg StackInGroupoids.toSchPseudofunctor
        arrowHomotopyA1Stack_X))).obj x).fiber.down.as) =
      b ≫ (((map (eqToHom (congrArg StackInGroupoids.toSchPseudofunctor
        arrowHomotopyA1Stack_X))).obj y).fiber.down.as)) :
    ∃ f : x ⟶ y, f.base = b := by
  refine ⟨⟨b, eqToHom ?_⟩, rfl⟩
  exact congrArg (fun m => ULift.up (Discrete.mk m)) h

end HodgeAtoms.Stack
