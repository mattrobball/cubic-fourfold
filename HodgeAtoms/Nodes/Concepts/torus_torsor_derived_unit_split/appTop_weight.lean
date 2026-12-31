module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.ComoduleAction
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Basic
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.spec_weight
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.transport_smul

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti
open scoped CategoryTheory.Obj MonObj

namespace HodgeAtoms.Stack

universe u

/-- Pullback on global functions commutes with the projectors attached
to two affine presentations of actions of the same diagonalizable group. -/
theorem weightProj_appTop_of_isModHom {R Λ : Type u} [CommRing R] [CommGroup Λ]
    {G W W' : Over (Spec (CommRingCat.of R))} [GrpObj G]
    (e : G ≅ ((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
      (op (CommHopfAlgCat.of R (MonoidAlgebra R Λ)))).X) [IsMonHom e.hom]
    [IsAffine W.left] [IsAffine W'.left] [ModObj G W] [ModObj G W']
    (u : W ⟶ W') [IsModHom G u] :
    let A := Γ(W.left, ⊤)
    let A' := Γ(W'.left, ⊤)
    let alg : Algebra R A :=
      (W.hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom).toAlgebra
    let alg' : Algebra R A' :=
      (W'.hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom).toAlgebra
    let F := AlgebraicGeometry.algSpec (CommRingCat.of R)
    ∀ (i : W ≅ F.obj (op (CommAlgCat.of R A)))
      (i' : W' ≅ F.obj (op (CommAlgCat.of R A')))
      [inst : ComoduleAlgebra R (MonoidAlgebra R Λ) A]
      [inst' : ComoduleAlgebra R (MonoidAlgebra R Λ) A'],
      i.hom.left = W.left.isoSpec.hom → i'.hom.left = W'.left.isoSpec.hom →
      ComoduleAlgebra.specModObj R (MonoidAlgebra R Λ) A = ModObj.ofIso e i →
      ComoduleAlgebra.specModObj R (MonoidAlgebra R Λ) A' = ModObj.ofIso e i' →
      ∀ (w : Λ) (a : A'), u.left.appTop.hom (Comodule.weightProj R Λ A' w a) =
        Comodule.weightProj R Λ A w (u.left.appTop.hom a) := by
  intro A A' alg alg' F i i' inst inst' hi hi' hm hm'
  have hcomp : W.hom.appTop = W'.hom.appTop ≫ u.left.appTop := by
    rw [← Scheme.Hom.comp_appTop, Over.w u]
  let f : A' →ₐ[R] A :=
    { toRingHom := u.left.appTop.hom
      commutes' := fun x => congrArg (fun p : Γ(Spec (CommRingCat.of R), ⊤) ⟶ Γ(W.left, ⊤) =>
        p.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom x)) hcomp.symm }
  let v := F.map (CommAlgCat.ofHom f).op
  have hv : v ≫ i'.inv = i.inv ≫ u := by
    apply (cancel_epi i.hom).1
    rw [i.hom_inv_id_assoc]
    apply (cancel_mono i'.hom).1
    rw [Category.assoc, Category.assoc, i'.inv_hom_id, Category.comp_id]
    apply Over.OverMorphism.ext
    have hl : v.left = Spec.map u.left.appTop := TauCeti.algSpec_map_left_ofAlgHom R f
    rw [Over.comp_left, Over.comp_left, hl, hi, hi']
    exact Scheme.isoSpec_hom_naturality u.left
  have hw := weightProj_of_spec_equivariance (Λ := Λ) f
  dsimp only at hw
  rw [hm, hm'] at hw
  apply hw
  intro D g x
  apply (cancel_mono i'.inv).1
  rw [Category.assoc, hv, ← Category.assoc, ofIso_smul_point_inv e i,
    ofIso_smul_point_inv e i', Category.assoc x, hv, IsModHom.map_smul, Category.assoc]

end HodgeAtoms.Stack
