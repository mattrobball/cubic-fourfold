module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianDerivedComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_pasting_mate_pasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison_of_cell.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianDerivedComparison.api
import StacksFrontier.AlgebraicGeometry.FunctorsAndMorphisms.IntegralTransformQcoh.SourceChangeCoherence.ChainComp

/-!
# Pasting of the derived base-change comparisons of Cartesian squares
-/

public section

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe u

namespace HodgeAtoms

/-- The composite of two mates, with a change of the composite functors on both sides, is the mate
of the pasted cell. -/
private theorem mates_paste
    {S X T P U Q : Type*} [Category* S] [Category* X] [Category* T] [Category* P]
    [Category* U] [Category* Q]
    {f : S ⥤ X} {fR : X ⥤ S} (adjF : f ⊣ fR) {q : T ⥤ P} {qR : P ⥤ T} (adjQ : q ⊣ qR)
    {r : U ⥤ Q} {rR : Q ⥤ U} (adjR : r ⊣ rR)
    {g : S ⥤ T} {h : T ⥤ U} {k : S ⥤ U} {p : X ⥤ P} {pQ : P ⥤ Q} {pV : X ⥤ Q}
    (α : g ⋙ q ⟶ f ⋙ p) (β : h ⋙ r ⟶ q ⋙ pQ) (γ : k ⋙ r ⟶ f ⋙ pV)
    (u : k ⟶ g ⋙ h) (v : p ⋙ pQ ⟶ pV)
    (hPast : ∀ B : S, r.map (u.app B) ≫ (β.app (g.obj B) ≫ pQ.map (α.app B)) ≫
      v.app (f.obj B) = γ.app B) (A : X) :
    u.app (fR.obj A) ≫ h.map ((mateEquiv adjF adjQ α).app A) ≫
        (mateEquiv adjQ adjR β).app (p.obj A) ≫ rR.map (v.app A) =
      (mateEquiv adjF adjR γ).app A := by
  have h2 := Stacks.AlgebraicGeometry.mateEquiv_vpaste adjF adjQ adjR α β u v
  have h3 : (Functor.whiskerRight u r ≫ ((Functor.whiskerLeft g β ≫ Functor.whiskerRight α pQ) ≫
      Functor.whiskerLeft f v) : k ⋙ r ⟶ f ⋙ pV) = γ := by
    ext B
    simpa using hPast B
  rw [h3] at h2
  have h4 := congr_app h2 A
  simpa using h4.symm

/-- The formal identity between ten isomorphisms behind the pasting of two squares. -/
private theorem paste_isos {C : Type*} [Category* C] {a b c d e f h n : C}
    (x : a ≅ b) (tN : b ≅ n) (tr : a ≅ c) (td : c ≅ n) (tq : d ≅ c) (s₀ : d ≅ e) (tc : e ≅ n)
    (s₁ : f ≅ e) (y : f ≅ h) (tO : h ≅ n) (h₁ : x.hom ≫ tN.hom = tr.hom ≫ td.hom)
    (h₂ : s₀.hom ≫ tc.hom = tq.hom ≫ td.hom) (h₃ : s₁.hom ≫ tc.hom = y.hom ≫ tO.hom) :
    x.inv ≫ ((tr.hom ≫ tq.inv) ≫ s₀.hom ≫ s₁.inv) ≫ y.hom = tN.hom ≫ tO.inv := by
  have hy : s₁.inv ≫ y.hom = tc.hom ≫ tO.inv := by
    rw [Iso.inv_comp_eq, reassoc_of% h₃, Iso.hom_inv_id, Category.comp_id]
  simp only [Category.assoc]
  rw [hy, reassoc_of% h₂, Iso.inv_hom_id_assoc, ← reassoc_of% h₁, Iso.inv_hom_id_assoc]

/-- An automorphism equal to its own square is the identity. -/
private theorem iso_eq_refl_of_eq_trans_self {C : Type*} [Category* C] {X : C} (e : X ≅ X)
    (h : e = e ≪≫ e) : e = Iso.refl X := by
  have h' : e ≪≫ e.symm = (e ≪≫ e) ≪≫ e.symm := congrArg (fun x => x ≪≫ e.symm) h
  rw [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl] at h'
  exact h'.symm

/-- Identity isomorphisms on both sides of a composite can be dropped. -/
private theorem iso_trans_refl_eq {C : Type*} [Category* C] {X Y Z : C} (x : X ≅ Y) (y : Y ≅ Z) :
    x ≪≫ y ≪≫ Iso.refl Z = Iso.refl X ≪≫ x ≪≫ y := by
  simp

/-- An isomorphism followed by the identity and by its inverse cancels. -/
private theorem iso_cancel_refl {C : Type*} [Category* C] {X Y Z W : C} (x : X ≅ Y)
    (y : X ≅ Z) (z : Z ≅ W) : x ≪≫ Iso.refl Y ≪≫ x.symm ≪≫ y ≪≫ z = y ≪≫ z := by
  simp

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p
local notation "Cell[" Y "," X ";" f "," g "]" =>
  @Iso _ (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X

/-- The comparison of derived pullbacks attached to an identity 2-cell is the identity. -/
private theorem dmEtaleDerivedTwoMorphism_refl {P Q : StackInGroupoids.{u}}
    (hP : IsDeligneMumford P) (hQ : IsDeligneMumford Q) (t : StackInGroupoids.Hom Q P) :
    dmEtaleDerivedTwoMorphism hP hQ (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
      (F := Q.toSchPseudofunctor) (G := P.toSchPseudofunctor)) t) = Iso.refl _ := by
  obtain ⟨-, -, hVert, -⟩ := dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose_spec
  have h := hVert hP hQ (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
      (F := Q.toSchPseudofunctor) (G := P.toSchPseudofunctor)) t)
    (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
      (F := Q.toSchPseudofunctor) (G := P.toSchPseudofunctor)) t)
  simp only [Iso.trans_refl] at h
  exact iso_eq_refl_of_eq_trans_self _ h

/-- The derived base-change comparison of a Cartesian square is the mate of the comparison of the two
composite pullbacks given by the derived triangle comparisons. -/
theorem nodalCartesianDerivedComparison_eq_mate
    {X S Y T : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {g : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {q : StackInGroupoids.Hom Y T} (sq : Square[Y.toSchPseudofunctor; k, q; f, g])
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (A : DerivedCategory.{u + 1} (Mod[X])) :
    nodalCartesianDerivedComparison sq hX hS hY hT A =
      (mateEquiv
        (derivedPullbackDirectImageAdjunction _ _
          (inducedEtaleRingedToposMorphism f hS hX)).derivedAdj
        (derivedPullbackDirectImageAdjunction _ _
          (inducedEtaleRingedToposMorphism q hT hY)).derivedAdj
        (dmEtaleDerivedTriangleComparison g q (q.vcomp g) (Iso.refl _) hT hS hY ≪≫
          (dmEtaleDerivedTriangleComparison f k (q.vcomp g) (cartesianSquareCell sq)
            hX hS hY).symm).hom).app A := by
  obtain ⟨-, -, -, -, -, -, -, hCompEq⟩ :=
    dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose_spec
  rw [nodalCartesianDerivedComparison_def, dmDerivedBaseChangeComparisonOfCell_eq,
    ← hCompEq hS hT hY g q, ← hCompEq hS hX hY f k, dmEtaleDerivedTriangleComparison_eq,
    dmEtaleDerivedTriangleComparison_eq, dmEtaleDerivedTwoMorphism_refl, Iso.trans_refl,
    Iso.trans_symm, Iso.symm_symm_eq]

/-- Derived base-change comparisons of Cartesian squares paste: if the 2-cell of the outer square is
the paste of the 2-cells of the two inner squares, up to the given identifications of the composite
maps, then the outer comparison is the composite of the two inner ones. -/
@[blueprint "nodal_cartesian_derived_comparison_paste"]
theorem nodalCartesianDerivedComparison_paste
    {X S Y T Z W : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S}
    {k : StackInGroupoids.Hom Y X} {g : StackInGroupoids.Hom T S}
    {q : StackInGroupoids.Hom Y T}
    {i : StackInGroupoids.Hom Z Y} {j : StackInGroupoids.Hom W T}
    {r : StackInGroupoids.Hom Z W}
    {kOuter : StackInGroupoids.Hom Z X} {gOuter : StackInGroupoids.Hom W S}
    (sq₁ : Square[Y.toSchPseudofunctor; k, q; f, g])
    (sq₂ : Square[Z.toSchPseudofunctor; i, r; q, j])
    (outer : Square[Z.toSchPseudofunctor; kOuter, r; f, gOuter])
    (curveCell : Cell[Z,X;i.vcomp k,kOuter])
    (baseCell : Cell[W,S;j.vcomp g,gOuter])
    (hcoh : Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) curveCell f ≪≫
        cartesianSquareCell outer =
      (Pseudofunctor.StrongTrans.associator i k f ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i (cartesianSquareCell sq₁) ≪≫
        (Pseudofunctor.StrongTrans.associator i q g).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (cartesianSquareCell sq₂) g ≪≫
        Pseudofunctor.StrongTrans.associator r j g) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r baseCell)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W)
    (A : DerivedCategory.{u + 1} (Mod[X])) :
    (dmEtaleDerivedTriangleComparison g j gOuter baseCell hT hS hW).inv.app
        ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)).obj A) ≫
      (ringedToposTotalLeftPullback _ _ (inducedEtaleRingedToposMorphism j hT hW)).map
        (nodalCartesianDerivedComparison sq₁ hX hS hY hT A) ≫
      nodalCartesianDerivedComparison sq₂ hY hT hZ hW
        ((ringedToposTotalLeftPullback _ _ (inducedEtaleRingedToposMorphism k hX hY)).obj A) ≫
      (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism r hW hZ)).map
        ((dmEtaleDerivedTriangleComparison k i kOuter curveCell hY hX hZ).hom.app A) =
      nodalCartesianDerivedComparison outer hX hS hZ hW A := by
  have hwL : ∀ {P' Q' R' : SchPseudofunctor.{u}} (f' : P' ⟶ Q') (g' : Q' ⟶ R'),
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) f' (Iso.refl g') =
        Iso.refl (f' ≫ g') := by
    intro P' Q' R' f' g'
    apply Iso.ext
    simp only [Bicategory.whiskerLeftIso_hom, Iso.refl_hom, Bicategory.whiskerLeft_id]
  have hwR : ∀ {P' Q' R' : SchPseudofunctor.{u}} (f' : P' ⟶ Q') (g' : Q' ⟶ R'),
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (Iso.refl f') g' =
        Iso.refl (f' ≫ g') := by
    intro P' Q' R' f' g'
    apply Iso.ext
    simp only [Bicategory.whiskerRightIso_hom, Iso.refl_hom, Bicategory.id_whiskerRight]
  let cd : Cell[Z,S;(r.vcomp j).vcomp g,r.vcomp gOuter] :=
    Pseudofunctor.StrongTrans.associator r j g ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r baseCell
  let cc : Cell[Z,S;i.vcomp (q.vcomp g),r.vcomp gOuter] :=
    (Pseudofunctor.StrongTrans.associator i q g).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (cartesianSquareCell sq₂) g ≪≫ cd
  have R₁ := dmPastingTriangleReassociate g j r gOuter (r.vcomp j) (r.vcomp gOuter) hT hS hW hZ
    baseCell (Iso.refl _) (Iso.refl _) cd (by
      have h1 : Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
          (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
            (F := Z.toSchPseudofunctor) (G := T.toSchPseudofunctor)) (r.vcomp j)) g =
          Iso.refl _ := hwR _ _
      rw [h1]
      exact iso_trans_refl_eq _ _)
  have R₂ := dmPastingTriangleReassociate g q i (q.vcomp g) (r.vcomp j) (r.vcomp gOuter)
    hT hS hY hZ (Iso.refl _) (cartesianSquareCell sq₂) cc cd (by
      have h1 : Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i
          (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
            (F := Y.toSchPseudofunctor) (G := S.toSchPseudofunctor)) (q.vcomp g)) =
          Iso.refl _ := hwL _ _
      rw [h1]
      exact iso_cancel_refl _ _ _)
  have R₃ := dmPastingTriangleReassociate f k i (q.vcomp g) kOuter (r.vcomp gOuter)
    hX hS hY hZ (cartesianSquareCell sq₁) curveCell cc (cartesianSquareCell outer) (by
      rw [hcoh]
      simp only [cc, cd, Iso.trans_assoc])
  rw [nodalCartesianDerivedComparison_eq_mate, nodalCartesianDerivedComparison_eq_mate,
    nodalCartesianDerivedComparison_eq_mate]
  refine mates_paste _ _ _ _ _ _ _ _ (fun B => ?_) A
  have r₁ := congr_app (congrArg Iso.hom R₁) B
  have r₂ := congr_app (congrArg Iso.hom R₂) B
  have r₃ := congr_app (congrArg Iso.hom R₃) B
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Category.id_comp] at r₁ r₂ r₃
  have h := paste_isos
    ((dmStackDerivedPullback r hW hZ).mapIso
      ((dmEtaleDerivedTriangleComparison g j gOuter baseCell hT hS hW).app B))
    ((dmEtaleDerivedTriangleComparison gOuter r (r.vcomp gOuter) (Iso.refl _) hW hS hZ).app B)
    ((dmEtaleDerivedTriangleComparison j r (r.vcomp j) (Iso.refl _) hW hT hZ).app
      ((dmStackDerivedPullback g hS hT).obj B))
    ((dmEtaleDerivedTriangleComparison g (r.vcomp j) (r.vcomp gOuter) cd hT hS hZ).app B)
    ((dmEtaleDerivedTriangleComparison q i (r.vcomp j) (cartesianSquareCell sq₂) hY hT hZ).app
      ((dmStackDerivedPullback g hS hT).obj B))
    ((dmStackDerivedPullback i hY hZ).mapIso
      ((dmEtaleDerivedTriangleComparison g q (q.vcomp g) (Iso.refl _) hT hS hY).app B))
    ((dmEtaleDerivedTriangleComparison (q.vcomp g) i (r.vcomp gOuter) cc hY hS hZ).app B)
    ((dmStackDerivedPullback i hY hZ).mapIso
      ((dmEtaleDerivedTriangleComparison f k (q.vcomp g) (cartesianSquareCell sq₁)
        hX hS hY).app B))
    ((dmEtaleDerivedTriangleComparison k i kOuter curveCell hY hX hZ).app
      ((dmStackDerivedPullback f hS hX).obj B))
    ((dmEtaleDerivedTriangleComparison f kOuter (r.vcomp gOuter) (cartesianSquareCell outer)
      hX hS hZ).app B) r₁ r₂ r₃
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.map_comp]
  exact h

end HodgeAtoms
