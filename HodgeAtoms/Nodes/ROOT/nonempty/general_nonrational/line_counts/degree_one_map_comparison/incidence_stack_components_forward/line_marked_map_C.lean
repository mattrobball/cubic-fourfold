module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_forward.line_pointed_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_forward.line_pointed_stable_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_forward.line_pullback_euler
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.fiberEulerDegree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.fiber_euler_degree_identity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pullback_stable_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.fiberEulerDegree.api

public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The complex version of `p1LineMarkedMap`: a genus-zero two-marked prestable map to a smooth
projective complex variety over `Spec ℂ` with source `P1_ℂ` and base morphism the identity. -/
noncomputable def p1LineMarkedMapC
    (V : SmoothProjectiveComplexVariety)
    (lV : ProjectiveSpace (Fin 2) (Spec (CommRingCat.of ℂ)) ⟶ V.scheme)
    (hlV_base : lV ≫ V.structureMap =
      ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ)))
    (xj yi yj : ℂ) (d : ℂˣ) (hd : (d : ℂ) = yj - xj * yi) :
    HodgeAtoms.Stack.MarkedMapObject V.structureMap
      (𝟙 (Spec (CommRingCat.of ℂ))) 2 :=
  let P : TauCeti.AlgebraicGeometry.PointedPrestableFamily
      (Spec (CommRingCat.of ℂ)) 2 :=
    p1TwoMarkedFamily xj yi yj d hd
  have hp : P.total = ProjectiveSpace (Fin 2) (Spec (CommRingCat.of ℂ)) :=
    p1TwoMarkedFamily_total xj yi yj d hd
  have hcast_all : ∀ {X Y Z : Scheme.{0}} (h : X = Y) (f : Y ⟶ Z),
      eqToHom h ≫ f = h.symm ▸ f := by
    intro X Y Z h f
    cases h
    simp
  have hcast : eqToHom hp ≫
      ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ)) =
      hp.symm ▸ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ)) :=
    hcast_all hp _
  have hbase_eq : eqToHom hp ≫
      ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ)) = P.toBase :=
    hcast.trans (p1TwoMarkedFamily_toBase xj yi yj d hd).symm
  have hcomp : (eqToHom hp ≫ lV) ≫ V.structureMap =
      P.toBase ≫ 𝟙 (Spec (CommRingCat.of ℂ)) := by
    calc
      (eqToHom hp ≫ lV) ≫ V.structureMap
          = eqToHom hp ≫ (lV ≫ V.structureMap) := by rw [Category.assoc]
      _ = eqToHom hp ≫ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ)) := by
            rw [hlV_base]
      _ = P.toBase := hbase_eq
      _ = P.toBase ≫ 𝟙 (Spec (CommRingCat.of ℂ)) := by rw [Category.comp_id]
  let F : TauCeti.AlgebraicGeometry.PrestableMap
      (pullback.snd V.structureMap (𝟙 (Spec (CommRingCat.of ℂ)))) 2 :=
    { curve := P
      map := pullback.lift (eqToHom hp ≫ lV) P.toBase hcomp
      w := pullback.lift_snd _ _ _ }
  have hgenus : HodgeAtoms.Stack.GenusZero F.curve.toBase := by
    have hgenus_aux : ∀ {X : Scheme.{0}} (h : X =
        ProjectiveSpace (Fin 2) (Spec (CommRingCat.of ℂ))),
        HodgeAtoms.Stack.GenusZero (eqToHom h ≫
          ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ))) := by
      intro X h
      cases h
      simpa using p1_genusZero ℂ
    have hPbase : F.curve.toBase = P.toBase := rfl
    rw [hPbase, ← hbase_eq]
    exact hgenus_aux hp
  ⟨⟨F, hgenus⟩⟩

/-- The underlying curve of `p1LineMarkedMapC` is `p1TwoMarkedFamily`. -/
theorem p1LineMarkedMapC_curve
    (V : SmoothProjectiveComplexVariety)
    (lV : ProjectiveSpace (Fin 2) (Spec (CommRingCat.of ℂ)) ⟶ V.scheme)
    (hlV_base : lV ≫ V.structureMap =
      ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ)))
    (xj yi yj : ℂ) (d : ℂˣ) (hd : (d : ℂ) = yj - xj * yi) :
    (p1LineMarkedMapC V lV hlV_base xj yi yj d hd).of.obj.curve =
      p1TwoMarkedFamily xj yi yj d hd := by
  dsimp only [p1LineMarkedMapC]

/-- Projecting the map of `p1LineMarkedMapC` to the target gives `lV`, after transporting along
the curve identification. -/
theorem p1LineMarkedMapC_map_fst
    (V : SmoothProjectiveComplexVariety)
    (lV : ProjectiveSpace (Fin 2) (Spec (CommRingCat.of ℂ)) ⟶ V.scheme)
    (hlV_base : lV ≫ V.structureMap =
      ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ)))
    (xj yi yj : ℂ) (d : ℂˣ) (hd : (d : ℂ) = yj - xj * yi) :
    (p1LineMarkedMapC V lV hlV_base xj yi yj d hd).of.obj.map ≫
        pullback.fst V.structureMap (𝟙 (Spec (CommRingCat.of ℂ))) =
      eqToHom (congrArg TauCeti.AlgebraicGeometry.PointedPrestableFamily.total
          (p1LineMarkedMapC_curve V lV hlV_base xj yi yj d hd)) ≫
        eqToHom (p1TwoMarkedFamily_total xj yi yj d hd) ≫ lV := by
  dsimp only [p1LineMarkedMapC]
  rw [pullback.lift_fst]
  rfl

/-- The fibre Euler degree of `O(1)` on the line map `p1LineMarkedMapC` is one. -/
theorem p1LineMarkedMapC_fiberEulerDegree_eq_one
    (V : SmoothProjectiveComplexVariety)
    (iX : V.over ⟶ (standardProjectiveO1 5).1)
    (a b : Fin 6 → ℂ) (k l : Fin 6)
    (hai : a k = 1) (haj : a l = 0) (hbi : b k = 0) (hbj : b l = 1)
    (xj yi yj : ℂ) (d : ℂˣ) (hd : (d : ℂ) = yj - xj * yi)
    (lV : ProjectiveSpace (Fin 2) (Spec (CommRingCat.of ℂ)) ⟶ V.scheme)
    (hlV_base : lV ≫ V.structureMap =
      ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ)))
    (hl : ∀ (B : Type) [CommRing B] [Algebra ℂ B] (v : Fin 2 → B)
      (hv : Ideal.span (Set.range v) = ⊤)
      (hw : Ideal.span (Set.range fun k =>
        v 0 * algebraMap ℂ B (a k) + v 1 * algebraMap ℂ B (b k)) = ⊤),
      projectiveCoordinatePoint (R := ℂ) v hv ≫ lV ≫ iX.left ≫
          (standardProjectiveComparison 5).hom =
        projectiveCoordinatePoint (R := ℂ)
          (fun k => v 0 * algebraMap ℂ B (a k) + v 1 * algebraMap ℂ B (b k)) hw) :
    HodgeAtoms.HilbertGraph.fiberEulerDegree
        (p1LineMarkedMapC V lV hlV_base xj yi yj d hd).of.obj.curve.toBase
        ((p1LineMarkedMapC V lV hlV_base xj yi yj d hd).of.obj.map ≫
          pullback.fst V.structureMap (𝟙 (Spec (CommRingCat.of ℂ))))
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback iX.left).obj
          (standardProjectiveO1 5).2) ℂ (𝟙 (Spec (CommRingCat.of ℂ))) = 1 := by
  classical
  let P1 := ProjectiveSpace (Fin 2) (Spec (CommRingCat.of ℂ))
  let P := p1TwoMarkedFamily xj yi yj d hd
  let hp : P.total = P1 := p1TwoMarkedFamily_total xj yi yj d hd
  let ξ := p1LineMarkedMapC V lV hlV_base xj yi yj d hd
  let H : TauCeti.AlgebraicGeometry.InvertibleSheaf V.scheme :=
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback iX.left).obj
      (standardProjectiveO1 5).2
  have hmap_eq : ξ.of.obj.map ≫ pullback.fst V.structureMap (𝟙 (Spec (CommRingCat.of ℂ))) =
      eqToHom hp ≫ lV := by
    dsimp only [ξ, p1LineMarkedMapC, hp, P]
    rw [pullback.lift_fst]
  have hcast_comp : ∀ {X Y Z : Scheme.{0}} (h : X = Y) (f : X ⟶ Z),
      (h ▸ f : Y ⟶ Z) = eqToHom h.symm ≫ f := by
    intro X Y Z h f
    cases h
    simp
  have hbase_eq : ξ.of.obj.curve.toBase = eqToHom hp ≫
      ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ)) := by
    dsimp only [ξ, p1LineMarkedMapC, hp, P]
    rw [p1TwoMarkedFamily_toBase]
    exact hcast_comp hp.symm
      (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ)))
  let e : P.total ≅ P1 := eqToIso hp
  have he_base : ξ.of.obj.curve.toBase = e.hom ≫ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ)) := by
    simpa [e] using hbase_eq
  have he_map : ξ.of.obj.map ≫ pullback.fst V.structureMap (𝟙 (Spec (CommRingCat.of ℂ))) =
      e.hom ≫ lV := by
    simpa [e] using hmap_eq
  have hto : HodgeAtoms.HilbertGraph.fiberEulerDegree
      (e.hom ≫ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ))) (e.hom ≫ lV) H ℂ (𝟙 (Spec (CommRingCat.of ℂ))) = 1 := by
    rw [HodgeAtoms.HilbertGraph.fiberEulerDegree_of_iso_total e
      (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ))) lV H ℂ
      (𝟙 (Spec (CommRingCat.of ℂ)))]
    change HodgeAtoms.HilbertGraph.fiberEulerDegree
      (Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ)))).hom
      lV H ℂ (𝟙 (Spec (CommRingCat.of ℂ))) = 1
    rw [HodgeAtoms.HilbertGraph.fiberEulerDegree_identity
      (Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ)))) lV H]
    letI : P1.Over (Spec (CommRingCat.of ℂ)) := ⟨ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ))⟩
    have eulerEq : ∀ {Z : Scheme.{0}} [Z.Over (Spec (CommRingCat.of ℂ))]
        (A B : TauCeti.AlgebraicGeometry.InvertibleSheaf Z),
        (A.obj ≅ B.obj) →
        TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ A =
          TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ B := by
      intro Z _ A B eiso
      rw [TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree_def,
        TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree_def]
      rw [AlgebraicGeometry.Scheme.Modules.eulerCharBelow_congr ℂ eiso 2]
    have eSheaf : ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback lV).obj H).obj ≅
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (lV ≫ iX.left)).obj
          (standardProjectiveO1 5).2).obj := by
      change (Scheme.Modules.pullback lV).obj
          ((Scheme.Modules.pullback iX.left).obj (standardProjectiveO1 5).2.obj) ≅
        (Scheme.Modules.pullback (lV ≫ iX.left)).obj (standardProjectiveO1 5).2.obj
      exact (Scheme.Modules.pullbackComp lV iX.left).app (standardProjectiveO1 5).2.obj
    have hdeg := line_pullback_standardO1_eulerDegree_eq_one (X := V.scheme) iX.left
      a b k l hai haj hbi hbj lV hl
    have hbridge : TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback lV).obj H) =
        TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (lV ≫ iX.left)).obj
            (standardProjectiveO1 5).2) :=
      eulerEq _ _ eSheaf
    exact hbridge.trans hdeg
  have hfun : HodgeAtoms.HilbertGraph.fiberEulerDegree
      ξ.of.obj.curve.toBase
      (ξ.of.obj.map ≫ pullback.fst V.structureMap (𝟙 (Spec (CommRingCat.of ℂ))))
      H ℂ (𝟙 (Spec (CommRingCat.of ℂ))) =
      HodgeAtoms.HilbertGraph.fiberEulerDegree
        (e.hom ≫ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ))) (e.hom ≫ lV) H ℂ (𝟙 (Spec (CommRingCat.of ℂ))) := by
    rw [he_base, he_map]
    rfl
  exact hfun.trans hto

end HodgeAtoms
