module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.sheaf_hom_glue
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback.is_sheaf

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack Stack.MarkedCurveSections
set_option backward.isDefEq.respectTransparency false
universe u

set_option quotPrecheck false in
/-- The restriction of the total space of a family of curves to a chart of its base. -/
local notation "Chart(" A "," f ")" =>
  pullback (Over.hom (MarkedCurveFamily.space A)).hom (yoneda.map f)

/-- A map from the pulled-back total space of a glued family to the pullback of the total
space of the primed glued family along `t`, over the base chart and restricting to the given
piece maps composed with the primed inclusions on both pieces, is unique: it is determined by
the pushout of the pieces over the chart. -/
theorem curveTotal_eq_of_incl {T T' V : Scheme.{u}} (t : T ⟶ T') (f : V ⟶ T) (f' : V ⟶ T')
    (hf : f ≫ t = f') {n₁ n₂ k : ℕ}
    {A₁ : MarkedCurveFamily T n₁} {A₂ : MarkedCurveFamily T n₂} {A : MarkedCurveFamily T k}
    {A₁' : MarkedCurveFamily T' n₁} {A₂' : MarkedCurveFamily T' n₂} {A' : MarkedCurveFamily T' k}
    (θ₁ : A₁.space.left.obj ⟶ A₁'.space.left.obj) (θ₂ : A₂.space.left.obj ⟶ A₂'.space.left.obj)
    (l' : A₁'.space.left.obj ⟶ A'.space.left.obj) (r' : A₂'.space.left.obj ⟶ A'.space.left.obj)
    {P₁ : PointedPrestableFamily V n₁} {P₂ : PointedPrestableFamily V n₂}
    {P : PointedPrestableFamily V k} {P' : PointedPrestableFamily V k}
    {c₁ : Chart(A₁, f) ≅ yoneda.obj P₁.total} {c₂ : Chart(A₂, f) ≅ yoneda.obj P₂.total}
    {c : Chart(A, f) ≅ yoneda.obj P.total} {c' : Chart(A', f') ≅ yoneda.obj P'.total}
    (hc : c.hom ≫ yoneda.map P.toBase = pullback.snd _ _)
    {i₁ : Fin n₁} {i₂ : Fin n₂} {a : P₁.total ⟶ P.total} {b : P₂.total ⟶ P.total}
    (hpo : IsPushout (P₁.marking i₁) (P₂.marking i₂) a b)
    {Φ₀ Φ₁ : pullback A.space.hom.hom (yoneda.map f) ⟶
      pullback A'.space.hom.hom (yoneda.map t)}
    (hΦ₀ : Φ₀ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ yoneda.map f)
    (hΦ₁ : Φ₁ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ yoneda.map f)
    (h1₀ : (c₁.hom ≫ yoneda.map a ≫ c.inv) ≫ Φ₀ ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ θ₁ ≫ l')
    (h2₀ : (c₂.hom ≫ yoneda.map b ≫ c.inv) ≫ Φ₀ ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ θ₂ ≫ r')
    (h1₁ : (c₁.hom ≫ yoneda.map a ≫ c.inv) ≫ Φ₁ ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ θ₁ ≫ l')
    (h2₁ : (c₂.hom ≫ yoneda.map b ≫ c.inv) ≫ Φ₁ ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ θ₂ ≫ r') :
    Φ₀ = Φ₁ := by
  let Φh₀ : pullback A.space.hom.hom (yoneda.map f) ⟶ Chart(A', f') :=
    pullback.lift (Φ₀ ≫ pullback.fst _ _) (pullback.snd _ _) (by
      rw [Category.assoc, pullback.condition, ← Category.assoc, hΦ₀, Category.assoc,
        ← yoneda.map_comp, hf])
  let Φh₁ : pullback A.space.hom.hom (yoneda.map f) ⟶ Chart(A', f') :=
    pullback.lift (Φ₁ ≫ pullback.fst _ _) (pullback.snd _ _) (by
      rw [Category.assoc, pullback.condition, ← Category.assoc, hΦ₁, Category.assoc,
        ← yoneda.map_comp, hf])
  have hΦh₀fst : Φh₀ ≫ pullback.fst _ _ = Φ₀ ≫ pullback.fst _ _ := pullback.lift_fst _ _ _
  have hΦh₀snd : Φh₀ ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
  have hΦh₁fst : Φh₁ ≫ pullback.fst _ _ = Φ₁ ≫ pullback.fst _ _ := pullback.lift_fst _ _ _
  have hΦh₁snd : Φh₁ ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
  let D₀ : P.total ⟶ P'.total := yonedaEquiv (c.inv ≫ Φh₀ ≫ c'.hom)
  let D₁ : P.total ⟶ P'.total := yonedaEquiv (c.inv ≫ Φh₁ ≫ c'.hom)
  have hD₀ : yoneda.map D₀ = c.inv ≫ Φh₀ ≫ c'.hom := by
    have h : yonedaEquiv.symm D₀ = c.inv ≫ Φh₀ ≫ c'.hom := Equiv.symm_apply_apply _ _
    exact h
  have hD₁ : yoneda.map D₁ = c.inv ≫ Φh₁ ≫ c'.hom := by
    have h : yonedaEquiv.symm D₁ = c.inv ≫ Φh₁ ≫ c'.hom := Equiv.symm_apply_apply _ _
    exact h
  have hinv : c.inv ≫ pullback.snd _ _ = yoneda.map P.toBase := by
    rw [← hc, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hcancelD : ∀ {Z : SchemePresheaf.{u}}
      (Φh : pullback A.space.hom.hom (yoneda.map f) ⟶ Chart(A', f')) (g : Chart(A', f') ⟶ Z),
      yoneda.map a ≫ c.inv ≫ Φh ≫ c'.hom ≫ c'.inv ≫ g = yoneda.map a ≫ c.inv ≫ Φh ≫ g := by
    intro Z Φh g
    calc yoneda.map a ≫ c.inv ≫ Φh ≫ c'.hom ≫ c'.inv ≫ g
        = yoneda.map a ≫ c.inv ≫ Φh ≫ (c'.hom ≫ c'.inv) ≫ g := by
          simp only [Category.assoc]
      _ = yoneda.map a ≫ c.inv ≫ Φh ≫ g := by
          rw [Iso.hom_inv_id, Category.id_comp]
  have hcancelD' : ∀ {Z : SchemePresheaf.{u}}
      (Φh : pullback A.space.hom.hom (yoneda.map f) ⟶ Chart(A', f')) (g : Chart(A', f') ⟶ Z),
      yoneda.map b ≫ c.inv ≫ Φh ≫ c'.hom ≫ c'.inv ≫ g = yoneda.map b ≫ c.inv ≫ Φh ≫ g := by
    intro Z Φh g
    calc yoneda.map b ≫ c.inv ≫ Φh ≫ c'.hom ≫ c'.inv ≫ g
        = yoneda.map b ≫ c.inv ≫ Φh ≫ (c'.hom ≫ c'.inv) ≫ g := by
          simp only [Category.assoc]
      _ = yoneda.map b ≫ c.inv ≫ Φh ≫ g := by
          rw [Iso.hom_inv_id, Category.id_comp]
  have haD : a ≫ D₀ = a ≫ D₁ := by
    have hfst : (yoneda.map (a ≫ D₀) ≫ c'.inv) ≫ pullback.fst _ _ =
        (yoneda.map (a ≫ D₁) ≫ c'.inv) ≫ pullback.fst _ _ := by
      calc (yoneda.map (a ≫ D₀) ≫ c'.inv) ≫ pullback.fst _ _
          = yoneda.map a ≫ c.inv ≫ Φh₀ ≫ c'.hom ≫ c'.inv ≫ pullback.fst _ _ := by
            simp only [Category.assoc, yoneda.map_comp, hD₀]
        _ = yoneda.map a ≫ c.inv ≫ Φh₀ ≫ pullback.fst _ _ := hcancelD Φh₀ _
        _ = yoneda.map a ≫ c.inv ≫ Φ₀ ≫ pullback.fst _ _ := by rw [hΦh₀fst]
        _ = c₁.inv ≫ pullback.fst _ _ ≫ θ₁ ≫ l' := by
            have hh := congrArg (c₁.inv ≫ ·) h1₀
            simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp] at hh
            simp only [Category.assoc] at hh
            exact hh
        _ = yoneda.map a ≫ c.inv ≫ Φ₁ ≫ pullback.fst _ _ := by
            have hh := congrArg (c₁.inv ≫ ·) h1₁
            simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp] at hh
            simp only [Category.assoc] at hh
            exact hh.symm
        _ = yoneda.map a ≫ c.inv ≫ Φh₁ ≫ pullback.fst _ _ := by rw [← hΦh₁fst]
        _ = (yoneda.map (a ≫ D₁) ≫ c'.inv) ≫ pullback.fst _ _ := by
            rw [← hcancelD Φh₁ (pullback.fst _ _)]
            simp only [Category.assoc, yoneda.map_comp, hD₁]
    have hsnd : (yoneda.map (a ≫ D₀) ≫ c'.inv) ≫ pullback.snd _ _ =
        (yoneda.map (a ≫ D₁) ≫ c'.inv) ≫ pullback.snd _ _ := by
      have e0 : (yoneda.map (a ≫ D₀) ≫ c'.inv) ≫ pullback.snd _ _ =
          yoneda.map (a ≫ P.toBase) := by
        calc (yoneda.map (a ≫ D₀) ≫ c'.inv) ≫ pullback.snd _ _
            = yoneda.map a ≫ c.inv ≫ Φh₀ ≫ c'.hom ≫ c'.inv ≫ pullback.snd _ _ := by
              simp only [Category.assoc, yoneda.map_comp, hD₀]
          _ = yoneda.map a ≫ c.inv ≫ Φh₀ ≫ pullback.snd _ _ := hcancelD Φh₀ _
          _ = yoneda.map a ≫ c.inv ≫ pullback.snd _ _ := by rw [hΦh₀snd]
          _ = yoneda.map (a ≫ P.toBase) := by rw [hinv, ← yoneda.map_comp]
      have e1 : (yoneda.map (a ≫ D₁) ≫ c'.inv) ≫ pullback.snd _ _ =
          yoneda.map (a ≫ P.toBase) := by
        calc (yoneda.map (a ≫ D₁) ≫ c'.inv) ≫ pullback.snd _ _
            = yoneda.map a ≫ c.inv ≫ Φh₁ ≫ c'.hom ≫ c'.inv ≫ pullback.snd _ _ := by
              simp only [Category.assoc, yoneda.map_comp, hD₁]
          _ = yoneda.map a ≫ c.inv ≫ Φh₁ ≫ pullback.snd _ _ := hcancelD Φh₁ _
          _ = yoneda.map a ≫ c.inv ≫ pullback.snd _ _ := by rw [hΦh₁snd]
          _ = yoneda.map (a ≫ P.toBase) := by rw [hinv, ← yoneda.map_comp]
      exact e0.trans e1.symm
    have key : yoneda.map (a ≫ D₀) ≫ c'.inv = yoneda.map (a ≫ D₁) ≫ c'.inv :=
      pullback.hom_ext hfst hsnd
    have h2 : yoneda.map (a ≫ D₀) = yoneda.map (a ≫ D₁) :=
      ((by rw [Category.assoc, Iso.inv_hom_id, Category.comp_id] :
        (yoneda.map (a ≫ D₀) ≫ c'.inv) ≫ c'.hom = yoneda.map (a ≫ D₀)).symm.trans
        ((congrArg (· ≫ c'.hom) key).trans
          (by rw [Category.assoc, Iso.inv_hom_id, Category.comp_id])))
    exact (yonedaEquiv (X := P₁.total) (F := yoneda.obj P'.total)).symm.injective h2
  have hbD : b ≫ D₀ = b ≫ D₁ := by
    have hfst : (yoneda.map (b ≫ D₀) ≫ c'.inv) ≫ pullback.fst _ _ =
        (yoneda.map (b ≫ D₁) ≫ c'.inv) ≫ pullback.fst _ _ := by
      calc (yoneda.map (b ≫ D₀) ≫ c'.inv) ≫ pullback.fst _ _
          = yoneda.map b ≫ c.inv ≫ Φh₀ ≫ c'.hom ≫ c'.inv ≫ pullback.fst _ _ := by
            simp only [Category.assoc, yoneda.map_comp, hD₀]
        _ = yoneda.map b ≫ c.inv ≫ Φh₀ ≫ pullback.fst _ _ := hcancelD' Φh₀ _
        _ = yoneda.map b ≫ c.inv ≫ Φ₀ ≫ pullback.fst _ _ := by rw [hΦh₀fst]
        _ = c₂.inv ≫ pullback.fst _ _ ≫ θ₂ ≫ r' := by
            have hh := congrArg (c₂.inv ≫ ·) h2₀
            simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp] at hh
            simp only [Category.assoc] at hh
            exact hh
        _ = yoneda.map b ≫ c.inv ≫ Φ₁ ≫ pullback.fst _ _ := by
            have hh := congrArg (c₂.inv ≫ ·) h2₁
            simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp] at hh
            simp only [Category.assoc] at hh
            exact hh.symm
        _ = yoneda.map b ≫ c.inv ≫ Φh₁ ≫ pullback.fst _ _ := by rw [← hΦh₁fst]
        _ = (yoneda.map (b ≫ D₁) ≫ c'.inv) ≫ pullback.fst _ _ := by
            rw [← hcancelD' Φh₁ (pullback.fst _ _)]
            simp only [Category.assoc, yoneda.map_comp, hD₁]
    have hsnd : (yoneda.map (b ≫ D₀) ≫ c'.inv) ≫ pullback.snd _ _ =
        (yoneda.map (b ≫ D₁) ≫ c'.inv) ≫ pullback.snd _ _ := by
      have e0 : (yoneda.map (b ≫ D₀) ≫ c'.inv) ≫ pullback.snd _ _ =
          yoneda.map (b ≫ P.toBase) := by
        calc (yoneda.map (b ≫ D₀) ≫ c'.inv) ≫ pullback.snd _ _
            = yoneda.map b ≫ c.inv ≫ Φh₀ ≫ c'.hom ≫ c'.inv ≫ pullback.snd _ _ := by
              simp only [Category.assoc, yoneda.map_comp, hD₀]
          _ = yoneda.map b ≫ c.inv ≫ Φh₀ ≫ pullback.snd _ _ := hcancelD' Φh₀ _
          _ = yoneda.map b ≫ c.inv ≫ pullback.snd _ _ := by rw [hΦh₀snd]
          _ = yoneda.map (b ≫ P.toBase) := by rw [hinv, ← yoneda.map_comp]
      have e1 : (yoneda.map (b ≫ D₁) ≫ c'.inv) ≫ pullback.snd _ _ =
          yoneda.map (b ≫ P.toBase) := by
        calc (yoneda.map (b ≫ D₁) ≫ c'.inv) ≫ pullback.snd _ _
            = yoneda.map b ≫ c.inv ≫ Φh₁ ≫ c'.hom ≫ c'.inv ≫ pullback.snd _ _ := by
              simp only [Category.assoc, yoneda.map_comp, hD₁]
          _ = yoneda.map b ≫ c.inv ≫ Φh₁ ≫ pullback.snd _ _ := hcancelD' Φh₁ _
          _ = yoneda.map b ≫ c.inv ≫ pullback.snd _ _ := by rw [hΦh₁snd]
          _ = yoneda.map (b ≫ P.toBase) := by rw [hinv, ← yoneda.map_comp]
      exact e0.trans e1.symm
    have key : yoneda.map (b ≫ D₀) ≫ c'.inv = yoneda.map (b ≫ D₁) ≫ c'.inv :=
      pullback.hom_ext hfst hsnd
    have h2 : yoneda.map (b ≫ D₀) = yoneda.map (b ≫ D₁) :=
      ((by rw [Category.assoc, Iso.inv_hom_id, Category.comp_id] :
        (yoneda.map (b ≫ D₀) ≫ c'.inv) ≫ c'.hom = yoneda.map (b ≫ D₀)).symm.trans
        ((congrArg (· ≫ c'.hom) key).trans
          (by rw [Category.assoc, Iso.inv_hom_id, Category.comp_id])))
    exact (yonedaEquiv (X := P₂.total) (F := yoneda.obj P'.total)).symm.injective h2
  have hDD : D₀ = D₁ := hpo.hom_ext haD hbD
  have e0 : c.inv ≫ Φh₀ = yoneda.map D₀ ≫ c'.inv := by
    calc c.inv ≫ Φh₀ = (c.inv ≫ Φh₀ ≫ c'.hom) ≫ c'.inv := by
          rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      _ = yoneda.map D₀ ≫ c'.inv := by rw [hD₀]
  have e1 : c.inv ≫ Φh₁ = yoneda.map D₁ ≫ c'.inv := by
    calc c.inv ≫ Φh₁ = (c.inv ≫ Φh₁ ≫ c'.hom) ≫ c'.inv := by
          rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      _ = yoneda.map D₁ ≫ c'.inv := by rw [hD₁]
  have hΦ : c.inv ≫ Φ₀ = c.inv ≫ Φ₁ := by
    apply pullback.hom_ext
    · calc (c.inv ≫ Φ₀) ≫ pullback.fst _ _
          = c.inv ≫ Φh₀ ≫ pullback.fst _ _ := by rw [Category.assoc, hΦh₀fst]
        _ = c.inv ≫ Φh₁ ≫ pullback.fst _ _ := by
            rw [← Category.assoc c.inv Φh₀ (pullback.fst _ _), e0, hDD, ← e1,
              Category.assoc c.inv Φh₁ (pullback.fst _ _)]
        _ = (c.inv ≫ Φ₁) ≫ pullback.fst _ _ := by rw [Category.assoc, hΦh₁fst]
    · rw [Category.assoc, Category.assoc, hΦ₀, hΦ₁]
  calc Φ₀ = c.hom ≫ c.inv ≫ Φ₀ := by
        rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    _ = c.hom ≫ c.inv ≫ Φ₁ := congrArg (c.hom ≫ ·) hΦ
    _ = Φ₁ := by rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]

/-- Two maps into a sheaf over `T'`, over `t : T ⟶ T'`, that agree after restricting to the
members of a covering family of `T` are equal. -/
theorem curveTotal_eq_of_local {T T' : Scheme.{u}} (t : T ⟶ T') {ι : Type u}
    {U : ι → Scheme.{u}} (f : ∀ i, U i ⟶ T)
    (hcover : Sieve.ofArrows U f ∈ Scheme.fppfTopology T)
    {F X₀ : SchemePresheaf.{u}} (hX : Presheaf.IsSheaf Scheme.fppfTopology X₀)
    (πF : F ⟶ yoneda.obj T) (πX : X₀ ⟶ yoneda.obj T') {α β : F ⟶ X₀}
    (hα : α ≫ πX = πF ≫ yoneda.map t) (hβ : β ≫ πX = πF ≫ yoneda.map t)
    (hloc : ∀ i, pullback.fst πF (yoneda.map (f i)) ≫ α =
      pullback.fst πF (yoneda.map (f i)) ≫ β) :
    α = β := by
  let Xt := pullback πX (yoneda.map t)
  let αh : F ⟶ Xt := pullback.lift α πF hα
  let βh : F ⟶ Xt := pullback.lift β πF hβ
  have hαhfst : αh ≫ pullback.fst _ _ = α := pullback.lift_fst _ _ _
  have hαhsnd : αh ≫ pullback.snd _ _ = πF := pullback.lift_snd _ _ _
  have hβhfst : βh ≫ pullback.fst _ _ = β := pullback.lift_fst _ _ _
  have hβhsnd : βh ≫ pullback.snd _ _ = πF := pullback.lift_snd _ _ _
  have hYT : Presheaf.IsSheaf Scheme.fppfTopology (yoneda.obj T) :=
    (isSheaf_iff_isSheaf_of_type _ _).2
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)
  have hYT' : Presheaf.IsSheaf Scheme.fppfTopology (yoneda.obj T') :=
    (isSheaf_iff_isSheaf_of_type _ _).2
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)
  have hXt : Presheaf.IsSheaf Scheme.fppfTopology Xt :=
    isSheaf_pullback _ _ _ hX hYT hYT'
  obtain ⟨θ₀, hθ₀, hung⟩ := sheafHomGlue f hcover hXt πF (pullback.snd πX (yoneda.map t))
    (fun i => pullback.fst πF (yoneda.map (f i)) ≫ αh)
    (fun i => by rw [Category.assoc, hαhsnd, pullback.condition])
    (by
      intro V q i k g h hg hh
      rw [← Category.assoc, ← Category.assoc, pullback.lift_fst, pullback.lift_fst])
  have hαh : αh = θ₀ := hung αh ⟨hαhsnd, fun i => rfl⟩
  have hβh : βh = θ₀ := hung βh ⟨hβhsnd, fun i => by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, hβhfst, hαhfst, hloc i]
    · rw [Category.assoc, Category.assoc, hβhsnd, hαhsnd]⟩
  calc α = αh ≫ pullback.fst _ _ := hαhfst.symm
    _ = βh ≫ pullback.fst _ _ := by rw [hαh, hβh]
    _ = β := hβhfst

end HodgeAtoms

