module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- The point of `W` obtained from `z : κ' → V0` through the cartesian squares has the expected
images in `U` and in the algebraic space `A`. -/
@[blueprint "well_nigh_affine_coarse_among_spaces_local_factorization_invariant_affine_point_identities"]
theorem wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_invariantAffine_pointIdentities
    (W : StackInGroupoids.{u})
    (V : Scheme.{u})
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (U : Scheme.{u}) (w : StackInGroupoids.Hom W (schemeStack U)) (q : V ⟶ U)
    (hmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (v.vcomp w)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map q))))
    (A : AlgSpace.{u}) (h : StackInGroupoids.Hom W (ofAlgSpace A))
    (VA : Scheme.{u}) (a : yoneda.obj VA ⟶ A.obj)
    (κ : Scheme.{u}) (iV : κ ⟶ V)
    (xκ : W.toSchPseudofunctor.obj ⟨op κ⟩)
    (hxκ : pt (yoneda.obj U) ((w.app ⟨op κ⟩).toFunctor.obj xκ) = iV ≫ q)
    (κ' : Scheme.{u}) (r : κ' ⟶ κ) (j : κ' ⟶ VA) (p : κ' ⟶ V)
    (hj : pt A.obj ((h.app ⟨op κ'⟩).toFunctor.obj
        ((W.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj xκ)) = a.app (op κ') j)
    (hp : Nonempty
      ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map p)).vcomp v).app ⟨op κ'⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 κ'))) ≅
        (W.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj xκ))
    (W' : StackInGroupoids.{u}) (fst : StackInGroupoids.Hom W' W)
    (P : Scheme.{u}) (pV : P ⟶ V) (pW' : StackInGroupoids.Hom (schemeStack P) W')
    (hP : HodgeAtoms.Stack.IsTwoCartesian (C := schemeStack V) pW'
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map pV)) fst v)
    (W0 : StackInGroupoids.{u}) (ι : StackInGroupoids.Hom W0 W')
    (V0 : Scheme.{u}) (o : V0 ⟶ P) (π0 : StackInGroupoids.Hom (schemeStack V0) W0)
    (z : κ' ⟶ V0) (hz : z ≫ o ≫ pV = p)
    (hCart0 : HodgeAtoms.Stack.IsTwoCartesian (C := schemeStack P) π0
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)) ι pW') :
    pt (yoneda.obj U)
        ((w.app ⟨op κ'⟩).toFunctor.obj
          ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map z)).vcomp
              (π0.vcomp (ι.vcomp fst))).app
              ⟨op κ'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 κ'))))) =
      r ≫ iV ≫ q ∧
    pt A.obj
        ((h.app ⟨op κ'⟩).toFunctor.obj
          ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map z)).vcomp
              (π0.vcomp (ι.vcomp fst))).app
              ⟨op κ'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 κ'))))) =
      a.app (op κ') j := by
  classical
  obtain ⟨Qp, hapexp, hfstp, hsndp⟩ := hP
  obtain ⟨Q0, hapex0, hfst0, hsnd0⟩ := hCart0
  let θp := (TwoCartesianSquareAt.mk Qp hapexp hfstp hsndp).comm
  let θ0 := (TwoCartesianSquareAt.mk Q0 hapex0 hfst0 hsnd0).comm
  let idPt := ULift.up (Discrete.mk (𝟙 κ'))
  let sz := ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map z)).app ⟨op κ'⟩).toFunctor.obj idPt
  let sP := ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).app ⟨op κ'⟩).toFunctor.obj sz
  let sp1 := ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map pV)).app ⟨op κ'⟩).toFunctor.obj sP
  let sp := ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map p)).app ⟨op κ'⟩).toFunctor.obj idPt
  have hptsz : pt (yoneda.obj V0) sz = z := by
    show (𝟙 κ') ≫ z = z
    exact Category.id_comp z
  have hptSP : pt (yoneda.obj P) sP = z ≫ o := by
    show ((𝟙 κ') ≫ z) ≫ o = z ≫ o
    rw [Category.id_comp]
  have hptsp1 : pt (yoneda.obj V) sp1 = p := by
    show (((𝟙 κ') ≫ z) ≫ o) ≫ pV = p
    rw [Category.id_comp]
    exact hz
  have hptsp : pt (yoneda.obj V) sp = p := by
    show (𝟙 κ') ≫ p = p
    exact Category.id_comp p
  have hiso : (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map z)).vcomp
        (π0.vcomp (ι.vcomp fst))).app ⟨op κ'⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 κ'))) ≅
      (W.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj xκ := by
    calc ((fst.app ⟨op κ'⟩).toFunctor.obj ((ι.app ⟨op κ'⟩).toFunctor.obj
          ((π0.app ⟨op κ'⟩).toFunctor.obj sz)))
        ≅ (fst.app ⟨op κ'⟩).toFunctor.obj ((pW'.app ⟨op κ'⟩).toFunctor.obj sP) :=
          (fst.app ⟨op κ'⟩).toFunctor.mapIso
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp θ0 ⟨op κ'⟩)).app sz)
      _ ≅ (v.app ⟨op κ'⟩).toFunctor.obj sp1 :=
          (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp θp ⟨op κ'⟩)).app sP
      _ ≅ (v.app ⟨op κ'⟩).toFunctor.obj sp :=
          (v.app ⟨op κ'⟩).toFunctor.mapIso
            (CategoryTheory.Pseudofunctor.ofPresheaf.isoMk (hptsp1.trans hptsp.symm))
      _ ≅ (W.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj xκ := hp.some
  have hptw : pt (yoneda.obj U) ((w.app ⟨op κ'⟩).toFunctor.obj
        ((W.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj xκ)) =
      r ≫ iV ≫ q := by
    have hnat := hom_eq (yoneda.obj U)
      ((Cat.Hom.toNatIso (w.naturality r.op.toLoc)).app xκ).hom
    have h1 := hnat.trans (pt_map (F := yoneda.obj U) r
      ((w.app ⟨op κ⟩).toFunctor.obj xκ))
    rw [hxκ] at h1
    exact h1.trans (by simp)
  refine ⟨?_, ?_⟩
  · have hY := hom_eq (yoneda.obj U) (((w.app ⟨op κ'⟩).toFunctor.mapIso hiso).hom)
    exact hY.trans hptw
  · have hY := hom_eq A.obj (((h.app ⟨op κ'⟩).toFunctor.mapIso hiso).hom)
    exact hY.trans hj

end HodgeAtoms.Stack
