module

public import Other.AlgebraicGeometry.Cohomology.HypercohomologyNaturality
public import TauCeti.Algebra.Homology.LinearHomComplex.Basic
public meta import HodgeAtoms.Blueprint.Attr

@[expose] public section

universe v u

open CategoryTheory

open CochainComplex.HomComplex in
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.curve_line_bundle_euler_degree.zariski_coherent_cohomology.mathlib_sheaf_h_derived_sections.cohomology_transfer"]
theorem cohomology_transfer
    {A : Type u} [Category.{v} A] [Abelian A] (X : A)
    (Gamma : A ⥤ AddCommGrpCat) [Gamma.Additive]
    (eta : (preadditiveCoyonedaObj X ⋙ forget₂ _ _) ≅ Gamma)
    (n : ℕ) :
    let S := (TauCeti.linearHomComplexFunctor ℤ).obj
      (Opposite.op ((CochainComplex.singleFunctor A 0).obj X)) ⋙
        (forget₂ (ModuleCat.{v} ℤ) AddCommGrpCat.{v}).mapHomologicalComplex (ComplexShape.up ℤ)
    let θ (J : CochainComplex A ℤ) :=
      CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda X J ≪≫
        (NatIso.mapHomologicalComplex eta (ComplexShape.up ℤ)).app J
    let Q := HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.up ℤ) (n : ℤ)
    ∃ (α : ∀ J, CochainComplex.HomComplex.CohomologyClass
        ((CochainComplex.singleFunctor A 0).obj X) J (n : ℤ) ≃+
        ↥(((Gamma.mapHomologicalComplex (ComplexShape.up ℤ)).obj J).homology (n : ℤ))),
      (∀ J,
        let hJ := CochainComplex.HomComplex.homologyAddEquiv
          ((CochainComplex.singleFunctor A 0).obj X) J (n : ℤ);
        let uJ := (Q.mapIso (θ J)).addCommGroupIsoToAddEquiv;
        α J = hJ.symm.trans uJ) ∧
      (∀ (J K : CochainComplex A ℤ) (f : J ⟶ K)
        (x : CochainComplex.HomComplex.CohomologyClass
          ((CochainComplex.singleFunctor A 0).obj X) J (n : ℤ)),
        let hJ := CochainComplex.HomComplex.homologyAddEquiv
          ((CochainComplex.singleFunctor A 0).obj X) J (n : ℤ);
        let hK := CochainComplex.HomComplex.homologyAddEquiv
          ((CochainComplex.singleFunctor A 0).obj X) K (n : ℤ);
        α K (hK (Q.map (S.map f) (hJ.symm x))) =
          Q.map ((Gamma.mapHomologicalComplex (ComplexShape.up ℤ)).map f) (α J x)) ∧
      (∀ (J : CochainComplex A ℤ)
        (x : CochainComplex.HomComplex.CohomologyClass
          ((CochainComplex.singleFunctor A 0).obj X) J (n : ℤ)),
        let hJ := CochainComplex.HomComplex.homologyAddEquiv
          ((CochainComplex.singleFunctor A 0).obj X) J (n : ℤ);
        hJ (Q.map (S.map (𝟙 J)) (hJ.symm x)) = x) ∧
      (∀ (J K L : CochainComplex A ℤ) (f : J ⟶ K) (g : K ⟶ L)
        (x : CochainComplex.HomComplex.CohomologyClass
          ((CochainComplex.singleFunctor A 0).obj X) J (n : ℤ)),
        let hJ := CochainComplex.HomComplex.homologyAddEquiv
          ((CochainComplex.singleFunctor A 0).obj X) J (n : ℤ);
        let hK := CochainComplex.HomComplex.homologyAddEquiv
          ((CochainComplex.singleFunctor A 0).obj X) K (n : ℤ);
        let hL := CochainComplex.HomComplex.homologyAddEquiv
          ((CochainComplex.singleFunctor A 0).obj X) L (n : ℤ);
        hL (Q.map (S.map (f ≫ g)) (hJ.symm x)) =
          hL (Q.map (S.map g) (hK.symm (hK (Q.map (S.map f) (hJ.symm x)))))) := by
  intro S θ Q
  let G := Gamma.mapHomologicalComplex (ComplexShape.up ℤ)
  let base :
      S ≅
        (preadditiveCoyonedaObj X ⋙ forget₂ _ AddCommGrpCat).mapHomologicalComplex
          (ComplexShape.up ℤ) :=
    NatIso.ofComponents
      (fun J => CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda X J)
      (fun {J K} f => by
        have hPost :
            S.map f =
              CochainComplex.HomComplex.postcompMap
                ((CochainComplex.singleFunctor A 0).obj X) f := by
          ext n z
          dsimp [S, TauCeti.linearHomComplexFunctor,
            Functor.mapHomologicalComplex,
            TauCeti.linearHomComplexPostcomp,
            CochainComplex.HomComplex.postcompMap]
          exact TauCeti.linearHomComplexPostcomp_f_apply
            ((CochainComplex.singleFunctor A 0).obj X) f n z
        rw [hPost]
        exact CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda_naturality X f)
  let θ' := base ≪≫ NatIso.mapHomologicalComplex eta (ComplexShape.up ℤ)
  let alpha (J : CochainComplex A ℤ) :=
    (CochainComplex.HomComplex.homologyAddEquiv
      ((CochainComplex.singleFunctor A 0).obj X) J (n : ℤ)).symm.trans
      (Q.mapIso (θ'.app J)).addCommGroupIsoToAddEquiv
  refine ⟨alpha, fun J => rfl, ?_, ?_, ?_⟩
  · intro J K f x hJ hK
    have hNat : Q.map (S.map f) ≫ Q.map (θ'.hom.app K) =
        Q.map (θ'.hom.app J) ≫ Q.map (G.map f) := by
      simpa only [Functor.map_comp] using congrArg Q.map (θ'.hom.naturality f)
    have h := congrArg (fun (q : Q.obj (S.obj J) ⟶ Q.obj (G.obj K)) => q (hJ.symm x)) hNat
    exact (congrArg (Q.mapIso (θ'.app K)).addCommGroupIsoToAddEquiv
      (hK.symm_apply_apply _)).trans h
  · intro J x hJ
    have hQ : Q.map (S.map (𝟙 J)) = 𝟙 (Q.obj (S.obj J)) := by
      rw [S.map_id, Q.map_id]
    exact (congrArg hJ (congrArg (fun (q : Q.obj (S.obj J) ⟶ Q.obj (S.obj J)) =>
      q (hJ.symm x)) hQ)).trans (hJ.apply_symm_apply x)
  · intro J K L f g x hJ hK hL
    have hQ : Q.map (S.map (f ≫ g)) = Q.map (S.map f) ≫ Q.map (S.map g) := by
      rw [S.map_comp, Q.map_comp]
    exact (congrArg hL (congrArg (fun (q : Q.obj (S.obj J) ⟶ Q.obj (S.obj L)) =>
      q (hJ.symm x)) hQ)).trans
      (congrArg (fun y => hL (Q.map (S.map g) y)) (hK.symm_apply_apply _).symm)
