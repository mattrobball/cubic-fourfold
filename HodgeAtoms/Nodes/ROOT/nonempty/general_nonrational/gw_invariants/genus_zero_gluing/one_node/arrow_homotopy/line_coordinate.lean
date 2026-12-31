module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy_product
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.scheme_section_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy_geometry.api

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

variable {K : Type} [Field K]

local notation "S" => Spec (CommRingCat.of K)
local notation "Unit[" X "]" =>
  SheafOfModules.unit (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))
local notation "Hcoh(" X "," i ")" =>
  DerivedCategory.homologyFunctor (DifferentialStackModules X) i

/-- The coordinate function on the affine line: the global section of `A¹` corresponding
to the polynomial `X 0`. -/
noncomputable def arrowHomotopyCoordinateSection : Scheme.Γ.obj (Opposite.op (arrowHomotopyA1 K)) :=
  (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin 1) K))).inv (MvPolynomial.X 0)

/-- A map `f : Y ⟶ A¹` of stacks over `K`, transported to a morphism from `Y.X` to the
scheme stack of `A¹` along the identifications of the underlying stacks. -/
noncomputable def arrowHomotopyCoordinateMap {Y : StackOver S}
    (f : StackOver.Hom Y (arrowHomotopyA1Stack (K := K))) :
    StackInGroupoids.Hom Y.X (schemeStack (arrowHomotopyA1 K)) :=
  eqToHom (stackOverToOverLeft Y).symm ≫ f.left ≫
    eqToHom ((stackOverToOverLeft (arrowHomotopyA1Stack (K := K))).trans
      arrowHomotopyA1Stack_X)

/-- Pulling the coordinate section back along the point `c` of `A¹` gives the constant
section `c`. -/
theorem arrowHomotopyCoordinateSection_specMap (c : K) :
    (Scheme.Γ.map (Spec.map
        (CommRingCat.ofHom (MvPolynomial.eval (fun _ : Fin 1 => c)))).op)
        arrowHomotopyCoordinateSection =
      (Scheme.ΓSpecIso (CommRingCat.of K)).inv c := by
  have hnat : (Scheme.Spec.rightOp ⋙ Scheme.Γ).map
        (CommRingCat.ofHom (MvPolynomial.eval (fun _ : Fin 1 => c))) ≫
        Scheme.SpecΓIdentity.hom.app (CommRingCat.of K) =
      Scheme.SpecΓIdentity.hom.app
          (CommRingCat.of (MvPolynomial (Fin 1) K)) ≫
        CommRingCat.ofHom (MvPolynomial.eval (fun _ : Fin 1 => c)) :=
    Scheme.SpecΓIdentity.hom.naturality _
  have h0 := ConcreteCategory.congr_hom hnat arrowHomotopyCoordinateSection
  simp only [Functor.comp_map, ConcreteCategory.comp_apply] at h0
  have hhomt : (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin 1) K))).hom
        arrowHomotopyCoordinateSection =
      MvPolynomial.X 0 :=
    ConcreteCategory.congr_hom (Scheme.ΓSpecIso _).inv_hom_id _
  have hhomt' : Scheme.SpecΓIdentity.hom.app (CommRingCat.of (MvPolynomial (Fin 1) K))
        arrowHomotopyCoordinateSection =
      MvPolynomial.X 0 := hhomt
  rw [hhomt'] at h0
  have hval : (Scheme.ΓSpecIso (CommRingCat.of K)).hom
        ((Scheme.Γ.map (Spec.map
          (CommRingCat.ofHom (MvPolynomial.eval (fun _ : Fin 1 => c)))).op)
          arrowHomotopyCoordinateSection) = c := by
    have h0' : Scheme.SpecΓIdentity.hom.app (CommRingCat.of K)
          ((Scheme.Γ.map (Spec.map
            (CommRingCat.ofHom (MvPolynomial.eval (fun _ : Fin 1 => c)))).op)
            arrowHomotopyCoordinateSection) =
        (MvPolynomial.eval (fun _ : Fin 1 => c)) (MvPolynomial.X 0) := h0
    exact h0'.trans (by simp)
  have key : (Scheme.ΓSpecIso (CommRingCat.of K)).inv
        ((Scheme.ΓSpecIso (CommRingCat.of K)).hom
          ((Scheme.Γ.map (Spec.map
            (CommRingCat.ofHom (MvPolynomial.eval (fun _ : Fin 1 => c)))).op)
            arrowHomotopyCoordinateSection)) =
      ((Scheme.Γ.map (Spec.map
          (CommRingCat.ofHom (MvPolynomial.eval (fun _ : Fin 1 => c)))).op)
          arrowHomotopyCoordinateSection) :=
    ConcreteCategory.congr_hom (Scheme.ΓSpecIso (CommRingCat.of K)).hom_inv_id
      ((Scheme.Γ.map (Spec.map
          (CommRingCat.ofHom (MvPolynomial.eval (fun _ : Fin 1 => c)))).op)
          arrowHomotopyCoordinateSection)
  rw [← key, hval]
/-- Pulling the coordinate section back along the point `0` of `A¹` gives zero. -/
theorem arrowHomotopyCoordinateSection_pt0 :
    (Scheme.Γ.map (arrowHomotopyPt0A1 (K := K)).op) arrowHomotopyCoordinateSection = 0 := by
  rw [arrowHomotopyPt0A1_eq, arrowHomotopyCoordinateSection_specMap]
  simp

/-- Pulling the coordinate section back along the point `1` of `A¹` gives one. -/
theorem arrowHomotopyCoordinateSection_pt1 :
    (Scheme.Γ.map (arrowHomotopyPt1A1 (K := K)).op) arrowHomotopyCoordinateSection = 1 := by
  rw [arrowHomotopyPt1A1_eq, arrowHomotopyCoordinateSection_specMap]
  simp

/-- Multiplication by the coordinate of `f` pulls back to zero along
any `g` on which `f` is the point `0`, transported-tester form. -/
theorem arrowHomotopyCoordinateMap_zero {Y : StackOver S} (hY : IsDeligneMumford Y.X)
    (f : StackOver.Hom Y (arrowHomotopyA1Stack (K := K)))
    {G : StackOver S} (hG : IsDeligneMumford G.X) (g : StackInGroupoids.Hom G.X Y.X)
    (h : StackInGroupoids.Hom G.X (arrowHomotopyPtStack (K := K)).X)
    (hne : Nonempty ((g ≫ f.left : G.X.toSchPseudofunctor ⟶ _) ≅
        h ≫ (arrowHomotopyPt0A1Stack (K := K)).left))
    (A : DifferentialStackModules Y.X) :
    (dmModulePullback g hY hG).map ((λ_ A).inv ≫
        (dmSchemeSectionEndo (arrowHomotopyCoordinateMap f) arrowHomotopyCoordinateSection ▷ A) ≫
        (λ_ A).hom) = 0 := by
  obtain ⟨e₀⟩ := hne
  rw [dmModulePullback_map_dmSchemeSectionEndo g hY hG (arrowHomotopyCoordinateMap f)
    arrowHomotopyCoordinateSection A]
  let h' : StackInGroupoids.Hom G.X (schemeStack (Spec (CommRingCat.of K))) :=
    h ≫ eqToHom arrowHomotopyPtStack_X
  have heq : dmSchemeSectionEndo
        (Pseudofunctor.StrongTrans.vcomp g (arrowHomotopyCoordinateMap f))
        arrowHomotopyCoordinateSection =
      dmSchemeSectionEndo (Pseudofunctor.StrongTrans.vcomp h' (eqToHom (arrowHomotopyPtStack_X.symm.trans
          (stackOverToOverLeft (arrowHomotopyPtStack (K := K))).symm) ≫
        (arrowHomotopyPt0A1Stack (K := K)).left ≫
        eqToHom ((stackOverToOverLeft (arrowHomotopyA1Stack (K := K))).trans
          arrowHomotopyA1Stack_X)))
        arrowHomotopyCoordinateSection := by
    apply dmSchemeSectionEndo_eq_of_pt_eq
    intro U j
    have hmid : (((eqToHom ((stackOverToOverLeft (arrowHomotopyA1Stack (K := K))).trans
              arrowHomotopyA1Stack_X)).app ⟨j.1⟩).toFunctor.obj
          (((g ≫ f.left : G.X.toSchPseudofunctor ⟶ _).app ⟨j.1⟩).toFunctor.obj
            ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2))))).down.as =
        (((eqToHom ((stackOverToOverLeft (arrowHomotopyA1Stack (K := K))).trans
              arrowHomotopyA1Stack_X)).app ⟨j.1⟩).toFunctor.obj
          (((h ≫ (arrowHomotopyPt0A1Stack (K := K)).left).app ⟨j.1⟩).toFunctor.obj
            ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2))))).down.as :=
      Discrete.eq_of_hom (show Discrete.mk _ ⟶ Discrete.mk _ from
        (((eqToHom ((stackOverToOverLeft (arrowHomotopyA1Stack (K := K))).trans
              arrowHomotopyA1Stack_X))).app ⟨j.1⟩).toFunctor.map
          ((e₀.hom.as.app ⟨j.1⟩).toNatTrans.app ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2)))))
    calc (((Pseudofunctor.StrongTrans.vcomp g (arrowHomotopyCoordinateMap f)).app ⟨j.1⟩).toFunctor.obj
          ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2)))).down.as =
        (((eqToHom ((stackOverToOverLeft (arrowHomotopyA1Stack (K := K))).trans
              arrowHomotopyA1Stack_X)).app ⟨j.1⟩).toFunctor.obj
          (((g ≫ f.left : G.X.toSchPseudofunctor ⟶ _).app ⟨j.1⟩).toFunctor.obj
            ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2))))).down.as := rfl
      _ = (((eqToHom ((stackOverToOverLeft (arrowHomotopyA1Stack (K := K))).trans
              arrowHomotopyA1Stack_X)).app ⟨j.1⟩).toFunctor.obj
          (((h ≫ (arrowHomotopyPt0A1Stack (K := K)).left).app ⟨j.1⟩).toFunctor.obj
            ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2))))).down.as := hmid
      _ = (((Pseudofunctor.StrongTrans.vcomp h' (eqToHom (arrowHomotopyPtStack_X.symm.trans
          (stackOverToOverLeft (arrowHomotopyPtStack (K := K))).symm) ≫
        (arrowHomotopyPt0A1Stack (K := K)).left ≫
        eqToHom ((stackOverToOverLeft (arrowHomotopyA1Stack (K := K))).trans
          arrowHomotopyA1Stack_X))).app ⟨j.1⟩).toFunctor.obj
          ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2)))).down.as :=
        arrowHomotopyPt0A1Stack_eqToHom_vcomp_pt_down_as h U j
  rw [heq]
  have hval : dmSchemeSectionEndo (Pseudofunctor.StrongTrans.vcomp h' (eqToHom (arrowHomotopyPtStack_X.symm.trans
          (stackOverToOverLeft (arrowHomotopyPtStack (K := K))).symm) ≫
        (arrowHomotopyPt0A1Stack (K := K)).left ≫
        eqToHom ((stackOverToOverLeft (arrowHomotopyA1Stack (K := K))).trans
          arrowHomotopyA1Stack_X)))
      arrowHomotopyCoordinateSection = 0 := by
    apply dmSchemeSectionEndo_eq_zero_of_pullback
    intro U j
    rw [arrowHomotopyPt0A1Stack_vcomp_pt_down_as]
    simp only [op_comp, Functor.map_comp, CommRingCat.hom_comp, RingHom.comp_apply,
      arrowHomotopyCoordinateSection_pt0]
    exact map_zero _
  rw [hval]
  simp

/-- Multiplication by the coordinate of `f` pulls back to the identity along
any `g` on which `f` is the point `1`, transported-tester form. -/
theorem arrowHomotopyCoordinateMap_one {Y : StackOver S} (hY : IsDeligneMumford Y.X)
    (f : StackOver.Hom Y (arrowHomotopyA1Stack (K := K)))
    {G : StackOver S} (hG : IsDeligneMumford G.X) (g : StackInGroupoids.Hom G.X Y.X)
    (h : StackInGroupoids.Hom G.X (arrowHomotopyPtStack (K := K)).X)
    (hne : Nonempty ((g ≫ f.left : G.X.toSchPseudofunctor ⟶ _) ≅
        h ≫ (arrowHomotopyPt1A1Stack (K := K)).left))
    (A : DifferentialStackModules Y.X) :
    (dmModulePullback g hY hG).map ((λ_ A).inv ≫
        (dmSchemeSectionEndo (arrowHomotopyCoordinateMap f) arrowHomotopyCoordinateSection ▷ A) ≫
        (λ_ A).hom) = 𝟙 _ := by
  obtain ⟨e₁⟩ := hne
  rw [dmModulePullback_map_dmSchemeSectionEndo g hY hG (arrowHomotopyCoordinateMap f)
    arrowHomotopyCoordinateSection A]
  let h' : StackInGroupoids.Hom G.X (schemeStack (Spec (CommRingCat.of K))) :=
    h ≫ eqToHom arrowHomotopyPtStack_X
  have heq : dmSchemeSectionEndo
        (Pseudofunctor.StrongTrans.vcomp g (arrowHomotopyCoordinateMap f))
        arrowHomotopyCoordinateSection =
      dmSchemeSectionEndo (Pseudofunctor.StrongTrans.vcomp h' (eqToHom (arrowHomotopyPtStack_X.symm.trans
          (stackOverToOverLeft (arrowHomotopyPtStack (K := K))).symm) ≫
        (arrowHomotopyPt1A1Stack (K := K)).left ≫
        eqToHom ((stackOverToOverLeft (arrowHomotopyA1Stack (K := K))).trans
          arrowHomotopyA1Stack_X)))
        arrowHomotopyCoordinateSection := by
    apply dmSchemeSectionEndo_eq_of_pt_eq
    intro U j
    have hmid : (((eqToHom ((stackOverToOverLeft (arrowHomotopyA1Stack (K := K))).trans
              arrowHomotopyA1Stack_X)).app ⟨j.1⟩).toFunctor.obj
          (((g ≫ f.left : G.X.toSchPseudofunctor ⟶ _).app ⟨j.1⟩).toFunctor.obj
            ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2))))).down.as =
        (((eqToHom ((stackOverToOverLeft (arrowHomotopyA1Stack (K := K))).trans
              arrowHomotopyA1Stack_X)).app ⟨j.1⟩).toFunctor.obj
          (((h ≫ (arrowHomotopyPt1A1Stack (K := K)).left).app ⟨j.1⟩).toFunctor.obj
            ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2))))).down.as :=
      Discrete.eq_of_hom (show Discrete.mk _ ⟶ Discrete.mk _ from
        (((eqToHom ((stackOverToOverLeft (arrowHomotopyA1Stack (K := K))).trans
              arrowHomotopyA1Stack_X))).app ⟨j.1⟩).toFunctor.map
          ((e₁.hom.as.app ⟨j.1⟩).toNatTrans.app ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2)))))
    calc (((Pseudofunctor.StrongTrans.vcomp g (arrowHomotopyCoordinateMap f)).app ⟨j.1⟩).toFunctor.obj
          ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2)))).down.as =
        (((eqToHom ((stackOverToOverLeft (arrowHomotopyA1Stack (K := K))).trans
              arrowHomotopyA1Stack_X)).app ⟨j.1⟩).toFunctor.obj
          (((g ≫ f.left : G.X.toSchPseudofunctor ⟶ _).app ⟨j.1⟩).toFunctor.obj
            ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2))))).down.as := rfl
      _ = (((eqToHom ((stackOverToOverLeft (arrowHomotopyA1Stack (K := K))).trans
              arrowHomotopyA1Stack_X)).app ⟨j.1⟩).toFunctor.obj
          (((h ≫ (arrowHomotopyPt1A1Stack (K := K)).left).app ⟨j.1⟩).toFunctor.obj
            ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2))))).down.as := hmid
      _ = (((Pseudofunctor.StrongTrans.vcomp h' (eqToHom (arrowHomotopyPtStack_X.symm.trans
          (stackOverToOverLeft (arrowHomotopyPtStack (K := K))).symm) ≫
        (arrowHomotopyPt1A1Stack (K := K)).left ≫
        eqToHom ((stackOverToOverLeft (arrowHomotopyA1Stack (K := K))).trans
          arrowHomotopyA1Stack_X))).app ⟨j.1⟩).toFunctor.obj
          ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2)))).down.as :=
        arrowHomotopyPt1A1Stack_eqToHom_vcomp_pt_down_as h U j
  rw [heq]
  have hval : dmSchemeSectionEndo (Pseudofunctor.StrongTrans.vcomp h' (eqToHom (arrowHomotopyPtStack_X.symm.trans
          (stackOverToOverLeft (arrowHomotopyPtStack (K := K))).symm) ≫
        (arrowHomotopyPt1A1Stack (K := K)).left ≫
        eqToHom ((stackOverToOverLeft (arrowHomotopyA1Stack (K := K))).trans
          arrowHomotopyA1Stack_X)))
      arrowHomotopyCoordinateSection = 𝟙 _ := by
    apply dmSchemeSectionEndo_eq_one_of_pullback
    intro U j
    rw [arrowHomotopyPt1A1Stack_vcomp_pt_down_as]
    simp only [op_comp, Functor.map_comp, CommRingCat.hom_comp, RingHom.comp_apply,
      arrowHomotopyCoordinateSection_pt1]
    exact map_one _
  rw [hval]
  simp

/-- A map `f : Y ⟶ A¹` from a Deligne–Mumford stack has a coordinate `σ`, an endomorphism of the
structure sheaf of `Y`: multiplication by `σ` pulls back to zero along every map on which `f` is the point
`0`, and to the identity along every map on which `f` is the point `1`. -/
theorem exists_lineCoordinate {Y : StackOver S} (hY : IsDeligneMumford Y.X)
    (f : StackOver.Hom Y (arrowHomotopyA1Stack (K := K))) :
    ∃ σ : Unit[Y.X] ⟶ Unit[Y.X],
      ∀ {G : StackOver S} (hG : IsDeligneMumford G.X) (g : StackInGroupoids.Hom G.X Y.X)
        (h : StackInGroupoids.Hom G.X (arrowHomotopyPtStack (K := K)).X),
        (Nonempty ((g ≫ f.left : G.X.toSchPseudofunctor ⟶ _) ≅
            h ≫ (arrowHomotopyPt0A1Stack (K := K)).left) →
          ∀ A : DifferentialStackModules Y.X,
            (dmModulePullback g hY hG).map ((λ_ A).inv ≫ (σ ▷ A) ≫ (λ_ A).hom) = 0) ∧
        (Nonempty ((g ≫ f.left : G.X.toSchPseudofunctor ⟶ _) ≅
            h ≫ (arrowHomotopyPt1A1Stack (K := K)).left) →
          ∀ A : DifferentialStackModules Y.X,
            (dmModulePullback g hY hG).map ((λ_ A).inv ≫ (σ ▷ A) ≫ (λ_ A).hom) = 𝟙 _) := by
  refine ⟨dmSchemeSectionEndo (arrowHomotopyCoordinateMap f) arrowHomotopyCoordinateSection, ?_⟩
  intro G hG g h
  exact ⟨fun hne A => arrowHomotopyCoordinateMap_zero hY f hG g h hne A,
    fun hne A => arrowHomotopyCoordinateMap_one hY f hG g h hne A⟩

end HodgeAtoms.Stack
