module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_forward.local_line_family_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_forward.line_transition_affine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point.api

public section
open CategoryTheory AlgebraicGeometry Limits
namespace HodgeAtoms

attribute [local instance] IncidencePatchData.commRing IncidencePatchData.algebraC

local notation:max "S(" A ")" => Spec (CommRingCat.of A)
local notation:max "L(" A ")" => ProjectiveSpace (Fin 2) S(A)
local notation:max "π(" A ")" => ProjectiveSpace.toBase (Fin 2) S(A)

theorem incidenceLineLiftSpec {I : Inc.IdealSheafData} {X : Scheme.{0}} {iP5 : X ⟶ incidenceP5}
    (P Q : IncidencePatchData I)
    (D : LocalLineFamilyData X iP5 P.A P.x P.y P.i P.j P.d)
    (E : LocalLineFamilyData X iP5 Q.A Q.x Q.y Q.i Q.j Q.d)
    {B : Type} [CommRing B]
    (u : S(B) ⟶ S(P.A)) (v : S(B) ⟶ S(Q.A)) (huv : u ≫ P.cov = v ≫ Q.cov)
    (r : S(B) ⟶ L(P.A)) (hr : r ≫ π(P.A) = u) :
    ∃ s : S(B) ⟶ L(Q.A), s ≫ π(Q.A) = v ∧ s ≫ E.l = r ≫ D.l := by
  letI : Algebra P.A B := (Spec.preimage u).hom.toAlgebra
  letI : Algebra Q.A B := (Spec.preimage v).hom.toAlgebra
  letI : Algebra ℂ B := ((algebraMap P.A B).comp (algebraMap ℂ P.A)).toAlgebra
  letI : IsScalarTower ℂ P.A B := IsScalarTower.of_algebraMap_eq' rfl
  have hu : Spec.map (CommRingCat.ofHom (algebraMap P.A B)) = u := Spec.map_preimage u
  have hv : Spec.map (CommRingCat.ofHom (algebraMap Q.A B)) = v := Spec.map_preimage v
  letI : IsScalarTower ℂ Q.A B := by
    apply IsScalarTower.of_algebraMap_eq'
    change (algebraMap P.A B).comp (algebraMap ℂ P.A) = _
    suffices h : CommRingCat.ofHom ((algebraMap P.A B).comp (algebraMap ℂ P.A)) =
        CommRingCat.ofHom ((algebraMap Q.A B).comp (algebraMap ℂ Q.A)) from
      congrArg CommRingCat.Hom.hom h
    apply Spec.map_injective
    rw [CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp,
      hu, hv, ← P.overC, ← Q.overC, ← Category.assoc, huv, Category.assoc]
  have spanMap {A : Type} [CommRing A] [Algebra A B] (x : Fin 6 → A)
      (hx : Ideal.span (Set.range x) = ⊤) :
      Ideal.span (Set.range fun k => algebraMap A B (x k)) = ⊤ := by
    change Ideal.span (Set.range (algebraMap A B ∘ x)) = ⊤
    rw [Set.range_comp (algebraMap A B) x, ← Ideal.map_span, hx, Ideal.map_top]
  have hx := spanMap P.x P.hx
  have hy := spanMap P.y P.hy
  have hx' := spanMap Q.x Q.hx
  have hy' := spanMap Q.y Q.hy
  have compare (x : Fin 6 → P.A) (y : Fin 6 → Q.A)
      (h : Ideal.span (Set.range x) = ⊤) (k : Ideal.span (Set.range y) = ⊤)
      (f : I.subscheme ⟶ incidenceP5)
      (hp : P.cov ≫ f = projectiveCoordinatePoint (R := ℂ) x h)
      (hq : Q.cov ≫ f = projectiveCoordinatePoint (R := ℂ) y k) :
      projectiveCoordinatePoint (R := ℂ) (fun i => algebraMap P.A B (x i)) (spanMap x h) =
      projectiveCoordinatePoint (R := ℂ) (fun i => algebraMap Q.A B (y i)) (spanMap y k) := by
    refine (projectiveCoordinatePoint_map (IsScalarTower.toAlgHom ℂ P.A B) x h
      (spanMap x h)).symm.trans (Eq.trans ?_
        (projectiveCoordinatePoint_map (IsScalarTower.toAlgHom ℂ Q.A B) y k (spanMap y k)))
    change Spec.map (CommRingCat.ofHom (algebraMap P.A B)) ≫ _ =
      Spec.map (CommRingCat.ofHom (algebraMap Q.A B)) ≫ _
    rw [hu, hv, ← hp, ← hq, ← Category.assoc, huv, Category.assoc]
  obtain ⟨g, hg, he⟩ := line_transition_affine
    P.x P.y D.a D.b P.i P.j P.hx P.hy D.x_rel D.y_rel D.hai D.haj D.hbi D.hbj P.d P.hd D.l D.hl
    Q.x Q.y E.a E.b Q.i Q.j Q.hx Q.hy E.x_rel E.y_rel E.hai E.haj E.hbi E.hbj Q.d Q.hd E.l E.hl
    hx hx' hy hy' (compare _ _ _ _ _ P.hfst Q.hfst) (compare _ _ _ _ _ P.hsnd Q.hsnd)
  let e := projectiveLineBaseChangeIso (A := P.A) (K := B)
  let b := Spec.map (CommRingCat.ofHom (algebraMap P.A B))
  have hb : r ≫ π(P.A) = 𝟙 S(B) ≫ b := by rw [Category.id_comp, hr]; exact hu.symm
  have hπ : e.hom ≫ π(B) = pullback.snd π(P.A) b :=
    projectiveLineBaseChangeIso_hom_toBase
  refine ⟨pullback.lift r (𝟙 S(B)) hb ≫ e.hom ≫ g, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, hg, ← Category.assoc e.hom, hπ,
      ← Category.assoc, pullback.lift_snd, Category.id_comp, hv]
  · rw [Category.assoc, Category.assoc, he, Iso.hom_inv_id_assoc,
      ← Category.assoc, pullback.lift_fst]

end HodgeAtoms

