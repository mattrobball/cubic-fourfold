module
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.derived_homology.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.complex_square.api
public section
open CategoryTheory Limits DerivedCategory
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
universe u v
variable {A B C D : Type v} [Category.{u} A] [Category.{u} B] [Category.{u} C] [Category.{u} D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory.{u} A] [HasDerivedCategory.{u} B]
  [HasDerivedCategory.{u} C] [HasDerivedCategory.{u} D]
  (F : A ⥤ B) (K : B ⥤ D) (G : A ⥤ C) (L : C ⥤ D)
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [K.Additive] [PreservesFiniteLimits K] [PreservesFiniteColimits K]
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]

local notation "H[" A "," n "]" => DerivedCategory.homologyFunctor A n
local notation "D[" F "]" => Functor.mapDerivedCategory F
local notation "T[" F "," n "]" => Functor.mapDerivedCategoryCompHomologyFunctorIso F n
local notation "QF[" F "]" => Functor.mapDerivedCategoryFactors F
local notation "C[" F "]" => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)

local notation "m[" a "]" => NatTrans.mapHomologicalComplex a (ComplexShape.up ℤ)

variable {P : A ⥤ B} {R : B ⥤ D} {S : A ⥤ C} {V : C ⥤ D}
  [P.Additive] [R.Additive] [S.Additive] [V.Additive]
  {p : DerivedCategory A ⥤ DerivedCategory B} {r : DerivedCategory B ⥤ DerivedCategory D}
  {s : DerivedCategory A ⥤ DerivedCategory C} {v : DerivedCategory C ⥤ DerivedCategory D}
  (α : P ≅ F) (β : R ≅ K) (γ : S ≅ G) (δ : V ≅ L)
  (a : p ≅ D[F]) (b : r ≅ D[K]) (d : s ≅ D[G]) (e : v ≅ D[L])
  (η : Q ⋙ p ⟶ C[P] ⋙ Q) (θ : Q ⋙ r ⟶ C[R] ⋙ Q)
  (μ : Q ⋙ s ⟶ C[S] ⋙ Q) (ν : Q ⋙ v ⟶ C[V] ⋙ Q)
  (ha : ∀ X, a.hom.app (Q.obj X) = η.app X ≫ Q.map ((m[α.hom]).app X) ≫ (QF[F]).inv.app X)
  (hb : ∀ X, b.hom.app (Q.obj X) = θ.app X ≫ Q.map ((m[β.hom]).app X) ≫ (QF[K]).inv.app X)
  (hd : ∀ X, d.hom.app (Q.obj X) = μ.app X ≫ Q.map ((m[γ.hom]).app X) ≫ (QF[G]).inv.app X)
  (he : ∀ X, e.hom.app (Q.obj X) = ν.app X ≫ Q.map ((m[δ.hom]).app X) ≫ (QF[L]).inv.app X)

include ha hb in
/-- Normalize successive derived comparisons by the two termwise comparisons. -/
theorem markedExactPair (X : CochainComplex A ℤ) :
    b.hom.app (p.obj (Q.obj X)) ≫ (D[K]).map (a.hom.app (Q.obj X)) ≫
      (D[K]).map ((QF[F]).hom.app X) ≫ (QF[K]).hom.app ((C[F]).obj X) =
    (r.map (η.app X) ≫ θ.app ((C[P]).obj X)) ≫
      Q.map ((C[R]).map ((m[α.hom]).app X) ≫ (m[β.hom]).app ((C[F]).obj X)) := by
  have hn := θ.naturality ((m[α.hom]).app X)
  simp only [Functor.comp_map] at hn
  rw [← b.hom.naturality_assoc, ← b.hom.naturality_assoc]
  dsimp only [Functor.comp_obj]
  rw [hb, ha]
  simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_app]
  have hx := ((QF[F]).app X).inv_hom_id_map r
  dsimp at hx
  rw [reassoc_of% hx, reassoc_of% hn]
  dsimp only [Functor.comp_obj]
  rw [Category.comp_id]

omit [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits K] [PreservesFiniteColimits K]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L] in
/-- The square of ordinary functors commutes on complexes degree by degree. -/
theorem markedExactCochainSquare (σ : P ⋙ R ⟶ S ⋙ V) (j : F ⋙ K ≅ G ⋙ L)
    (hj : ∀ X, σ.app X ≫ V.map (γ.hom.app X) ≫ δ.hom.app (G.obj X) =
      R.map (α.hom.app X) ≫ β.hom.app (F.obj X) ≫ j.hom.app X)
    (X : CochainComplex A ℤ) :
    (mapCochainSquare σ).app X ≫ (C[V]).map ((m[γ.hom]).app X) ≫
      (m[δ.hom]).app ((C[G]).obj X) =
    (C[R]).map ((m[α.hom]).app X) ≫ (m[β.hom]).app ((C[F]).obj X) ≫
      (mapCochainSquare j.hom).app X := by
  apply HomologicalComplex.hom_ext
  intro n
  simp only [HomologicalComplex.comp_f, mapCochainSquare_app_f]
  exact hj (X.X n)

/-- Paste a square through its two normalized sides. -/
theorem markedExactSquarePaste {M : Type*} [Category* M] {X Y X' Y' U V U' V' : M}
    (a : X ≅ X') (b : Y ≅ Y') (i : X ⟶ Y)
    (x : X ⟶ U) (y : Y ⟶ V) (x' : X' ⟶ U') (y' : Y' ⟶ V')
    (u : U ⟶ U') (v : V ⟶ V') (f : U ⟶ V) (g : U' ⟶ V')
    (ha : a.hom ≫ x' = x ≫ u) (hb : b.hom ≫ y' = y ≫ v)
    (hi : i ≫ y = x ≫ f) (hg : f ≫ v = u ≫ g) :
    (a.inv ≫ i ≫ b.hom) ≫ y' = x' ≫ g := by
  rw [Category.assoc, Category.assoc, hb, reassoc_of% hi, hg, ← reassoc_of% ha, a.inv_hom_id_assoc]

include ha hb hd he in
/-- Under the comparison on complexes, the normalized derived square
induces the original square on homology. -/
theorem markedNormalizedExactSquare (σ : P ⋙ R ⟶ S ⋙ V) (j : F ⋙ K ≅ G ⋙ L)
    (hj : ∀ X, σ.app X ≫ V.map (γ.hom.app X) ≫ δ.hom.app (G.obj X) =
      R.map (α.hom.app X) ≫ β.hom.app (F.obj X) ≫ j.hom.app X)
    (i : p ⋙ r ≅ s ⋙ v)
    (hi : ∀ X, i.hom.app (Q.obj X) ≫ v.map (μ.app X) ≫ ν.app ((C[S]).obj X) =
      (r.map (η.app X) ≫ θ.app ((C[P]).obj X)) ≫ Q.map ((mapCochainSquare σ).app X)) :
    ∃ J : D[F] ⋙ D[K] ≅ D[G] ⋙ D[L],
      (∀ T, (D[K]).map (a.inv.app T) ≫ b.inv.app (p.obj T) ≫ i.hom.app T =
        J.hom.app T ≫ (D[L]).map (d.inv.app T) ≫ e.inv.app (s.obj T)) ∧
      ∀ (n : ℤ) (T : DerivedCategory A),
        (H[D,n]).map (J.hom.app T) ≫ (T[L,n]).hom.app ((D[G]).obj T) ≫ L.map ((T[G,n]).hom.app T) =
        (T[K,n]).hom.app ((D[F]).obj T) ≫ K.map ((T[F,n]).hom.app T) ≫ j.hom.app ((H[A,n]).obj T) := by
  let u := Functor.isoWhiskerLeft p b ≪≫ Functor.isoWhiskerRight a (D[K])
  let t := Functor.isoWhiskerLeft s e ≪≫ Functor.isoWhiskerRight d (D[L])
  let J := u.symm ≪≫ i ≪≫ t
  refine ⟨J, ?_, markedDerivedHomologySquare F K G L j.hom J.hom ?_⟩
  · intro T
    change _ = (u.inv.app T ≫ i.hom.app T ≫ t.hom.app T) ≫ t.inv.app T
    rw [Category.assoc, Category.assoc, t.hom_inv_id_app, Category.comp_id]
    exact (Category.assoc ((D[K]).map (a.inv.app T)) (b.inv.app (p.obj T)) (i.hom.app T)).symm
  intro X
  have h₁ := markedExactPair F K α β a b η θ ha hb X
  have h₂ := markedExactPair G L γ δ d e μ ν hd he X
  have h₃ := markedExactCochainSquare F K G L α β γ δ σ j hj X
  rw [← Category.assoc] at h₁ h₂
  rw [← Category.assoc _ _ ((mapCochainSquare j.hom).app X)] at h₃
  have h₅ := congrArg (fun z => Q.map z) h₃
  rw [Functor.map_comp, Functor.map_comp _ (_ ≫ _)] at h₅
  exact markedExactSquarePaste (u.app (Q.obj X)) (t.app (Q.obj X)) (i.hom.app (Q.obj X))
    _ _ _ _ _ _ _ _ h₁ h₂ (hi X) h₅

end HodgeAtoms.Stack
