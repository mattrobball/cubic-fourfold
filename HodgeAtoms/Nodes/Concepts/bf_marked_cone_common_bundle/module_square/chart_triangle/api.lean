module
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.chart_exact.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.exact_square.api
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

variable {E : Type v} [Category.{u} E] [Abelian E] [HasDerivedCategory.{u} E]
  (M : B ⥤ E) (N : D ⥤ E)
  [M.Additive] [PreservesFiniteLimits M] [PreservesFiniteColimits M]
  [N.Additive] [PreservesFiniteLimits N] [PreservesFiniteColimits N]
  {R : A ⥤ E} {S : C ⥤ E} [R.Additive] [S.Additive]
  {r : DerivedCategory A ⥤ DerivedCategory E} {s : DerivedCategory C ⥤ DerivedCategory E}
  (j : F ⋙ K ≅ G ⋙ L) (d : M ≅ K ⋙ N) (b : R ≅ F ⋙ M) (b' : S ≅ L ⋙ N)
  (z : R ⟶ G ⋙ S)
  (hz : ∀ X, b.hom.app X ≫ d.hom.app (F.obj X) ≫ N.map (j.hom.app X) =
    z.app X ≫ b'.hom.app (G.obj X))
  (η : Q ⋙ r ⟶ C[R] ⋙ Q) (θ : Q ⋙ s ⟶ C[S] ⋙ Q)
  (J : D[F] ⋙ D[K] ≅ D[G] ⋙ D[L]) (t : D[M] ≅ D[K] ⋙ D[N])
  (c : r ≅ D[F] ⋙ D[M]) (c' : s ≅ D[L] ⋙ D[N]) (y : r ≅ D[G] ⋙ s)
  (hJ : ∀ X, J.hom.app (Q.obj X) ≫ (D[L]).map ((QF[G]).hom.app X) ≫
      (QF[L]).hom.app ((C[G]).obj X) =
    ((D[K]).map ((QF[F]).hom.app X) ≫ (QF[K]).hom.app ((C[F]).obj X)) ≫
      Q.map ((mapCochainSquare j.hom).app X))
  (ht : ∀ X, t.hom.app (Q.obj X) ≫ (D[N]).map ((QF[K]).hom.app X) ≫
      (QF[N]).hom.app ((C[K]).obj X) =
    (QF[M]).hom.app X ≫ Q.map ((Functor.mapHomologicalComplexCompIso d.symm
      (ComplexShape.up ℤ)).inv.app X))
  (hc : ∀ X, c.hom.app (Q.obj X) ≫ (D[M]).map ((QF[F]).hom.app X) ≫
      (QF[M]).hom.app ((C[F]).obj X) = η.app X ≫ Q.map ((m[b.hom]).app X))
  (hc' : ∀ X, c'.hom.app (Q.obj X) ≫ (D[N]).map ((QF[L]).hom.app X) ≫
      (QF[N]).hom.app ((C[L]).obj X) = θ.app X ≫ Q.map ((m[b'.hom]).app X))
  (hy : ∀ X, y.hom.app (Q.obj X) ≫ s.map ((QF[G]).hom.app X) ≫
    θ.app ((C[G]).obj X) = η.app X ≫ Q.map ((m[z]).app X))

include hz in
omit [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]
  [HasDerivedCategory D] [HasDerivedCategory E]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits K] [PreservesFiniteColimits K]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [PreservesFiniteLimits M] [PreservesFiniteColimits M]
  [PreservesFiniteLimits N] [PreservesFiniteColimits N] in
/-- Termwise transport of the ordinary chart identity. -/
theorem markedChartTriangleComplex (X : CochainComplex A ℤ) :
    (m[b.hom]).app X ≫ (Functor.mapHomologicalComplexCompIso d.symm
      (ComplexShape.up ℤ)).inv.app ((C[F]).obj X) ≫
        (C[N]).map ((mapCochainSquare j.hom).app X) =
      (m[z]).app X ≫ (m[b'.hom]).app ((C[G]).obj X) := by
  apply HomologicalComplex.hom_ext
  intro n
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    mapCochainSquare_app_f, Functor.mapHomologicalComplexCompIso_inv_app_f]
  exact hz (X.X n)

include hz hJ ht hc hc' hy in
/-- The chart identity descends to arbitrary derived objects by localization. -/
theorem markedChartTriangle (T : DerivedCategory A) :
    c.hom.app T ≫ t.hom.app ((D[F]).obj T) ≫ (D[N]).map (J.hom.app T) =
      y.hom.app T ≫ c'.hom.app ((D[G]).obj T) := by
  let lhs : r ⟶ D[G] ⋙ D[L] ⋙ D[N] := c.hom ≫ Functor.whiskerLeft (D[F]) t.hom ≫
    (Functor.associator _ _ _).inv ≫ Functor.whiskerRight J.hom (D[N]) ≫
    (Functor.associator _ _ _).hom
  let rhs : r ⟶ D[G] ⋙ D[L] ⋙ D[N] := y.hom ≫ Functor.whiskerLeft (D[G]) c'.hom
  suffices h : lhs = rhs by
    simpa [lhs, rhs] using NatTrans.congr_app h T
  apply Localization.natTrans_ext Q (HomologicalComplex.quasiIso A (.up ℤ))
  intro X
  simp only [lhs, rhs, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_inv_app, Functor.associator_hom_app, Category.id_comp, Category.comp_id]
  have hn := (QF[N]).hom.naturality ((mapCochainSquare j.hom).app X)
  have ht' := t.hom.naturality ((QF[F]).hom.app X)
  have hc'' := c'.hom.naturality ((QF[G]).hom.app X)
  simp only [Functor.comp_map, Functor.comp_obj] at hn ht' hc''
  rw [← cancel_mono ((D[N]).map ((D[L]).map ((QF[G]).hom.app X)) ≫
    (D[N]).map ((QF[L]).hom.app ((C[G]).obj X)) ≫
      (QF[N]).hom.app ((C[L]).obj ((C[G]).obj X)))]
  simp only [Category.assoc]
  rw [← reassoc_of% hc'', hc', reassoc_of% hy,
    ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc (J.hom.app _),
    hJ, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
    ← reassoc_of% ht', hn, reassoc_of% ht, reassoc_of% hc]
  simp only [← Q.map_comp]
  rw [markedChartTriangleComplex F K G L M N j d b b' z hz X]

include hz hJ ht hc hc' in
/-- Remove the normalization of the global pullback from the chart triangle. -/
theorem markedChartTransportCancel
    {g : DerivedCategory A ⥤ DerivedCategory C} (a : g ≅ D[G]) (i : r ≅ g ⋙ s)
    (hi : ∀ X, i.hom.app (Q.obj X) ≫ s.map (a.hom.app (Q.obj X)) ≫
      s.map ((QF[G]).hom.app X) ≫ θ.app ((C[G]).obj X) =
      η.app X ≫ Q.map ((m[z]).app X))
    (T : DerivedCategory A) {q : (D[K]).obj ((D[F]).obj T) ⟶ (D[L]).obj (g.obj T)}
    (hq : q = J.hom.app T ≫ (D[L]).map (a.inv.app T)) :
    c.hom.app T ≫ t.hom.app ((D[F]).obj T) ≫ (D[N]).map q =
      i.hom.app T ≫ c'.hom.app (g.obj T) := by
  let y' := i ≪≫ Functor.isoWhiskerRight a s
  have h := markedChartTriangle F K G L M N j d b b' z hz η θ J t c c' y'
    hJ ht hc hc' (fun X => by
      change (_ ≫ s.map (a.hom.app _)) ≫ _ = _
      rw [Category.assoc]
      exact hi X) T
  have hn := c'.hom.naturality (a.inv.app T)
  simp only [Functor.comp_map] at hn
  rw [hq, Functor.map_comp, ← Category.assoc ((t.hom.app _)), ← Category.assoc]
  rw [h, Category.assoc, ← hn]
  change (i.hom.app T ≫ s.map (a.hom.app T)) ≫ _ = _
  rw [Category.assoc, ← s.map_comp_assoc, a.hom_inv_id_app, s.map_id, Category.id_comp]

end HodgeAtoms.Stack
