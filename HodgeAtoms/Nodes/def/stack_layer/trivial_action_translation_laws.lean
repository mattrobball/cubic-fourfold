module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_translation_arrow
import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_translations.api
import HodgeAtoms.Nodes.«def».stack_layer.trivial_torsor_equivariant_hom
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_cancel
import HodgeAtoms.Nodes.«def».stack_layer.pointed_torsor_family_evaluation
import HodgeAtoms.Nodes.Concepts.torsor_section_is_initial_labelled_point

/-! # Algebraic laws and naturality of trivial-action translations

For a trivial coherent action on a fibered category in groupoids `F`, the chosen translation
arrows on trivial `G`-torsors form a homomorphism from `G` and commute with every arrow of
trivial torsors that preserves the unit section. -/

public noncomputable section

open CategoryTheory CategoryTheory.Functor Opposite AlgebraicGeometry
open CartesianMonoidalCategory MonoidalCategory
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}} {G : Grp (Over S)}
  {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
  [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]

set_option quotPrecheck false in
local notation "TotalMaps" =>
  (Pseudofunctor.CoGrothendieck (strictPseudofunctor (trivialMapsDiagram G F (torsorTotalSpace G))))

set_option quotPrecheck false in
local notation "Maps" U:max =>
  (CoherentEquivariantMaps G (trivialCoherentAction (yonedaGrp.obj G) F)
    ((torsorTotalSpace G).obj ((trivialTorsorFunctor G).obj U)))

set_option quotPrecheck false in
local notation "unit" U:max =>
  (unitLabel (G := G) (Q := (torsorTotalSpace G).obj ((trivialTorsorFunctor G).obj U))
    ((trivialTorsorPointedFamily G).sec U))

/-- Translating by the identity element is the identity arrow. -/
theorem translationArrow_one (hF : ∀ V : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨V⟩)) {U : Over S}
    (ψ : Maps U) :
    translationArrow hF ψ (1 : ((trivialTorsorFunctor G).obj U).base ⟶ G.X) = 𝟙 _ := by
  refine SendsUnit.unique hF (trivialTorsor_hom_ext _ _ ?_)
    (translationArrow_sendsUnit hF ψ 1) SendsUnit.id
  rw [translationArrow_sec, one_smul]
  change (trivialTorsorPointedFamily G).sec U =
    (trivialTorsorPointedFamily G).sec U ≫
      ((torsorTotalSpace G).map (𝟙 ((trivialTorsorFunctor G).obj U))).hom
  rw [(torsorTotalSpace G).map_id]
  exact (Category.comp_id _).symm

omit [IsAffineHom G.X.hom] in
private theorem sendsUnit_congr {U : Over S} {ψ : Maps U} {y : TotalMaps}
    {α : (⟨(trivialTorsorFunctor G).obj U, ψ⟩ : TotalMaps) ⟶ y}
    {l : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)}
    {f₁ f₂ : ((trivialTorsorFunctor G).obj U).base ⟶ l.base.base.unop}
    {τ₁ τ₂ : (trivialPointValues G F (torsorTotalSpace G)
        (d := (trivialTorsorFunctor G).obj U) ψ).obj (unit U) ⟶
      (trivialPointValues G F (torsorTotalSpace G) y.fiber).obj l}
    (hf : f₁ = f₂) (hτ : τ₁ = τ₂) (h : SendsUnit α l f₁ τ₁) : SendsUnit α l f₂ τ₂ := by
  subst hf hτ
  exact h

private theorem coGroth_comp_base_of_eq {C : Type*} [Category* C]
    {P : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u + 1, u + 1}}
    {a b c : P.CoGrothendieck} (f : a ⟶ b) (g : b ⟶ c) (n : a ⟶ c) (hn : n = f ≫ g) :
    n.base = f.base ≫ g.base := by
  subst hn
  rfl

private theorem translation_mul_aux (hF : ∀ V : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨V⟩)) {U : Over S}
    {ψ : Maps U}
    (α β n k : (⟨(trivialTorsorFunctor G).obj U, ψ⟩ : TotalMaps) ⟶
      ⟨(trivialTorsorFunctor G).obj U, ψ⟩)
    (hn : n = α ≫ β)
    (hα : SendsUnit α (unit U) (𝟙 _) (𝟙 _))
    (hβ : SendsUnit β (unit U) (𝟙 _) (𝟙 _))
    (hk : SendsUnit k (unit U) (𝟙 _) (𝟙 _))
    (hb : α.base ≫ β.base = k.base) : n = k := by
  have hnb : n.base = k.base := (coGroth_comp_base_of_eq α β n hn).trans hb
  exact SendsUnit.unique hF hnb
    (sendsUnit_congr (Category.id_comp _) (Category.id_comp _) (SendsUnit.comp hα hβ n hn)) hk

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
private theorem mod_sec_comp_mul {X : Over S} {Q : Mod (Over S) G.X}
    (s : X ⟶ Q.X) (f₁ f₂ : Q ⟶ Q) (g h gh : X ⟶ G.X) (hgh : gh = g * h)
    (h₁ : s ≫ f₁.hom = g • s) (h₂ : s ≫ f₂.hom = h • s) :
    s ≫ (f₁ ≫ f₂).hom = gh • s := by
  subst hgh
  change s ≫ f₁.hom ≫ f₂.hom = (g * h) • s
  rw [← Category.assoc, h₁, IsModHom.map_smul, h₂, ← mul_smul]

private theorem trivialTorsor_hom_comp_mul {U : Over S}
    (a b c : (trivialTorsorFunctor G).obj U ⟶ (trivialTorsorFunctor G).obj U)
    (g h gh : ((trivialTorsorFunctor G).obj U).base ⟶ G.X) (hgh : gh = g * h)
    (ha : (trivialTorsorPointedFamily G).sec U ≫ ((torsorTotalSpace G).map a).hom =
      g • (trivialTorsorPointedFamily G).sec U)
    (hb : (trivialTorsorPointedFamily G).sec U ≫ ((torsorTotalSpace G).map b).hom =
      h • (trivialTorsorPointedFamily G).sec U)
    (hc : (trivialTorsorPointedFamily G).sec U ≫ ((torsorTotalSpace G).map c).hom =
      gh • (trivialTorsorPointedFamily G).sec U) :
    a ≫ b = c := by
  refine trivialTorsor_hom_ext (a ≫ b) c ?_
  have hcomp : ((torsorTotalSpace G).map (a ≫ b)).hom =
      ((torsorTotalSpace G).map a ≫ (torsorTotalSpace G).map b).hom :=
    congrArg Mod.Hom.hom ((torsorTotalSpace G).map_comp a b)
  exact (congrArg ((trivialTorsorPointedFamily G).sec U ≫ ·) hcomp).trans
    ((mod_sec_comp_mul ((trivialTorsorPointedFamily G).sec U)
      ((torsorTotalSpace G).map a) ((torsorTotalSpace G).map b) g h gh hgh ha hb).trans hc.symm)

private theorem translationArrow_mul_of_eq (hF : ∀ V : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    {U : Over S} (ψ : Maps U) (g h gh : ((trivialTorsorFunctor G).obj U).base ⟶ G.X)
    (hgh : gh = g * h) :
    translationArrow hF ψ g ≫ translationArrow hF ψ h = translationArrow hF ψ gh :=
  translation_mul_aux hF (translationArrow hF ψ g) (translationArrow hF ψ h)
    (translationArrow hF ψ g ≫ translationArrow hF ψ h) (translationArrow hF ψ gh) rfl
    (translationArrow_sendsUnit hF ψ g) (translationArrow_sendsUnit hF ψ h)
    (translationArrow_sendsUnit hF ψ gh)
    (trivialTorsor_hom_comp_mul
      (translationArrow hF ψ g).base (translationArrow hF ψ h).base (translationArrow hF ψ gh).base
      g h gh hgh
      (translationArrow_sec hF ψ g) (translationArrow_sec hF ψ h)
      (translationArrow_sec hF ψ gh))

/-- Translating by `g` then `h` equals translating by `g * h`. -/
theorem translationArrow_mul (hF : ∀ V : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨V⟩)) {U : Over S}
    (ψ : Maps U) (g h : ((trivialTorsorFunctor G).obj U).base ⟶ G.X) :
    translationArrow hF ψ g ≫ translationArrow hF ψ h = translationArrow hF ψ (g * h) :=
  translationArrow_mul_of_eq hF ψ g h (g * h) rfl

/-- Translating by `g` and `g⁻¹` are mutually inverse. -/
theorem translationArrow_mul_inv (hF : ∀ V : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨V⟩)) {U : Over S}
    (ψ : Maps U) (g : ((trivialTorsorFunctor G).obj U).base ⟶ G.X) :
    translationArrow hF ψ g ≫ translationArrow hF ψ g⁻¹ = 𝟙 _ := by
  rw [translationArrow_mul, mul_inv_cancel, translationArrow_one]

/-- Translating by `g⁻¹` and `g` are mutually inverse. -/
theorem translationArrow_inv_mul (hF : ∀ V : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨V⟩)) {U : Over S}
    (ψ : Maps U) (g : ((trivialTorsorFunctor G).obj U).base ⟶ G.X) :
    translationArrow hF ψ g⁻¹ ≫ translationArrow hF ψ g = 𝟙 _ := by
  rw [translationArrow_mul, inv_mul_cancel, translationArrow_one]

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
private theorem trivialPointMap_base_eq {D : Type*} [Category* D]
    (T : D ⥤ Mod (Over S) G.X)
    {w w' : (strictPseudofunctor (trivialMapsDiagram G F T)).CoGrothendieck}
    (α : w ⟶ w') (l : SchemeActionLabels G (T.obj w.base)) :
    (trivialPointMap G F T α l).base =
      eqToHom ((trivialPointValues_base w.fiber l).trans
        (trivialPointValues_base w'.fiber ((schemeActionLabelsMap G (T.map α.base)).obj l)).symm) := by
  let A := trivialCoherentAction (yonedaGrp.obj G) F
  let y : CoherentEquivariantMaps G A (T.obj w.base) :=
    (coherentEquivariantMapsPrecomp G A (T.map α.base)).obj w'.fiber
  have h : ((Functor.Fiber.fiberInclusion.obj
      (show CoherentEquivariantMaps G A (T.obj w.base) from w.fiber)).obj l).base =
      ((Functor.Fiber.fiberInclusion.obj y).obj l).base :=
    (Functor.congr_obj (show CoherentEquivariantMaps G A (T.obj w.base) from w.fiber).property l).trans
      (Functor.congr_obj y.property l).symm
  have hb := PointedTorsorFamily.hom_app_base A (x := w.fiber) (y := y) α.fiber l h
  have hf := congrArg (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))).map hb
  rw [eqToHom_map] at hf
  exact hf

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
private theorem pointValues_map_base_generic {D : Type*} [Category* D]
    (T : D ⥤ Mod (Over S) G.X) {x : D}
    (w : (trivialMapsDiagram G F T).obj (op x))
    {l m : SchemeActionLabels G (T.obj x)} (a : l ⟶ m) :
    ((trivialPointValues G F T w).map a).base =
      eqToHom (trivialPointValues_base w l) ≫ a.base.base ≫
        eqToHom (trivialPointValues_base w m).symm := by
  have h := Functor.congr_hom (show CoherentEquivariantMaps G
    (trivialCoherentAction (yonedaGrp.obj G) F) (T.obj x) from w).property a
  have h' := congrArg (fun u => (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))).map u) h
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map] at h'
  exact h'

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
private theorem groth_comp_eqToHom_base_id {C : Type*} [Category* C]
    {P : LocallyDiscrete C ⥤ᵖ Cat.{u, u + 1}}
    {a b c : P.Grothendieck} {x : C}
    (f : a ⟶ b) (hbc : b = c)
    (ha : a.base = x) (hb : b.base = x) (hc : c.base = x)
    (hf : f.base = eqToHom ha ≫ 𝟙 x ≫ eqToHom hb.symm) :
    (f ≫ eqToHom hbc).base = eqToHom (ha.trans hc.symm) := by
  subst hbc
  rw [eqToHom_refl, Category.comp_id, hf, Category.id_comp, eqToHom_trans]

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
private theorem groth_comp_eqToHom_base_vert {C : Type*} [Category* C]
    {P : LocallyDiscrete C ⥤ᵖ Cat.{u, u + 1}}
    {a b c : P.Grothendieck} {x : C}
    (f : a ⟶ b) (hbc : b = c)
    (ha : a.base = x) (hb : b.base = x) (hc : c.base = x)
    (hf : f.base = eqToHom (ha.trans hb.symm)) :
    (f ≫ eqToHom hbc).base = eqToHom (ha.trans hc.symm) := by
  subst hbc
  rw [eqToHom_refl, Category.comp_id, hf]

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
private theorem labelsMap_obj_comp_local {Q R M : Mod (Over S) G.X} (a : Q ⟶ R) (b : R ⟶ M)
    (c : Q ⟶ M) (h : c = a ≫ b) (l : SchemeActionLabels G Q) :
    (schemeActionLabelsMap G b).obj ((schemeActionLabelsMap G a).obj l) =
      (schemeActionLabelsMap G c).obj l := by
  subst h
  rfl

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
private theorem groth_cancel_initial_functor {A : Type*} [Category* A]
    (hF : ∀ V : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    (V : A ⥤ F.Grothendieck) {u₂ p q₁ q₂ r : A}
    (hu₂ : Limits.IsInitial u₂) (m : u₂ ⟶ p) (a₁ : p ⟶ q₁) (h₁ : q₁ = r)
    (ε₂ : u₂ ⟶ q₂) (m' : q₂ ⟶ r)
    (t_u₂ : V.obj u₂ ⟶ V.obj q₂) (t_p : V.obj p ⟶ V.obj r)
    (ht₂ : t_u₂ = V.map ε₂)
    (hnat : V.map m ≫ t_p = t_u₂ ≫ V.map m')
    (hbase : (V.map a₁ ≫ eqToHom (congrArg V.obj h₁)).base = t_p.base) :
    V.map a₁ ≫ eqToHom (congrArg V.obj h₁) = t_p := by
  have hL : V.map m ≫ (V.map a₁ ≫ eqToHom (congrArg V.obj h₁)) =
      V.map (m ≫ a₁ ≫ eqToHom h₁) := by
    rw [V.map_comp, V.map_comp, eqToHom_map]
  have hR : V.map m ≫ t_p = V.map (ε₂ ≫ m') := by
    rw [hnat, ht₂, V.map_comp]
  have heq : V.map m ≫ (V.map a₁ ≫ eqToHom (congrArg V.obj h₁)) = V.map m ≫ t_p := by
    rw [hL, hR]
    exact congrArg V.map (hu₂.hom_ext _ _)
  have : IsGroupoid (F.obj ⟨(V.obj p).base⟩) := hF _
  exact groth_cancel (V.map m) _ t_p hbase heq

private theorem comp_natural_heq_generic {C : Type*} [Category* C]
    {X Y₁ Y₂ Z₁ Z₂ Z₃ : C}
    (n₁ : X ⟶ Z₂) (n₂ : X ⟶ Z₃) (hZ : Z₂ = Z₃)
    (t₁ : X ⟶ Y₁) (α₁ : Y₁ ⟶ Z₁) (h₁ : Z₁ = Z₂)
    (α₀ : X ⟶ Y₂) (t₂ : Y₂ ⟶ Z₃)
    (v₁ : X ⟶ Y₁) (v₂ : Y₂ ⟶ Z₁)
    (hc₁ : n₁ = t₁ ≫ α₁ ≫ eqToHom h₁)
    (hc₂ : n₂ = α₀ ≫ t₂)
    (ht₁ : t₁ = v₁)
    (hnat₁ : v₁ ≫ α₁ = α₀ ≫ v₂)
    (hmid : v₂ ≫ eqToHom (h₁.trans hZ) = t₂) :
    HEq n₁ n₂ := by
  subst hZ
  subst h₁
  rw [eqToHom_refl, Category.comp_id] at hc₁ hmid
  rw [hc₁, hc₂, ht₁, hnat₁, hmid]

private theorem functor_nat_eqToHom_generic {A C : Type*} [Category* A] [Category* C]
    (V : A ⥤ C) {u₂ p q₁ q₂ r : A} (m : u₂ ⟶ p) (m' : q₁ ⟶ q₂) (h : q₂ = r)
    (f : V.obj p ⟶ V.obj q₂) (g : V.obj u₂ ⟶ V.obj q₁)
    (hnat : V.map m ≫ f = g ≫ V.map m') :
    V.map m ≫ (f ≫ eqToHom (congrArg V.obj h)) = g ≫ V.map (m' ≫ eqToHom h) := by
  rw [V.map_comp, eqToHom_map, ← Category.assoc, hnat, Category.assoc]

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
private theorem translation_natural_pointMap_generic {D : Type*} [Category* D]
    (hF : ∀ V : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    (T : D ⥤ Mod (Over S) G.X)
    {w₁ w₂ : (strictPseudofunctor (trivialMapsDiagram G F T)).CoGrothendieck}
    (t₁ : w₁ ⟶ w₁) (t₂ : w₂ ⟶ w₂) (α : w₁ ⟶ w₂)
    (n₁ n₂ : w₁ ⟶ w₂) (hn₁ : n₁ = t₁ ≫ α) (hn₂ : n₂ = α ≫ t₂)
    (hb : n₁.base = n₂.base)
    (u₁ : SchemeActionLabels G (T.obj w₁.base))
    (u₂ : SchemeActionLabels G (T.obj w₂.base))
    (hu₂ : Limits.IsInitial u₂)
    (ε₁ : u₁ ⟶ (schemeActionLabelsMap G (T.map t₁.base)).obj u₁)
    (hε₁ : ε₁.base.base = 𝟙 u₁.base.base)
    (ht₁ : trivialPointMap G F T t₁ u₁ = (trivialPointValues G F T w₁.fiber).map ε₁)
    (ε₂ : u₂ ⟶ (schemeActionLabelsMap G (T.map t₂.base)).obj u₂)
    (ht₂ : trivialPointMap G F T t₂ u₂ = (trivialPointValues G F T w₂.fiber).map ε₂) :
    HEq (trivialPointMap G F T n₁ u₁) (trivialPointMap G F T n₂ u₁) := by
  have hnb₁ : n₁.base = t₁.base ≫ α.base := coGroth_comp_base_of_eq t₁ α n₁ hn₁
  have hnb₂ : n₂.base = α.base ≫ t₂.base := coGroth_comp_base_of_eq α t₂ n₂ hn₂
  have hl₁ : (schemeActionLabelsMap G (T.map α.base)).obj
        ((schemeActionLabelsMap G (T.map t₁.base)).obj u₁) =
      (schemeActionLabelsMap G (T.map n₁.base)).obj u₁ :=
    labelsMap_obj_comp_local _ _ _ ((congrArg T.map hnb₁).trans (T.map_comp _ _)) u₁
  have hl₂ : (schemeActionLabelsMap G (T.map t₂.base)).obj
        ((schemeActionLabelsMap G (T.map α.base)).obj u₁) =
      (schemeActionLabelsMap G (T.map n₂.base)).obj u₁ :=
    labelsMap_obj_comp_local _ _ _ ((congrArg T.map hnb₂).trans (T.map_comp _ _)) u₁
  have hl₁₂ : (schemeActionLabelsMap G (T.map n₁.base)).obj u₁ =
      (schemeActionLabelsMap G (T.map n₂.base)).obj u₁ := by rw [hb]
  have hc₁ := trivialPointMap_comp (G := G) (F := F) (T := T) t₁ α n₁ hn₁ u₁
    (congrArg (trivialPointValues G F T w₂.fiber).obj hl₁)
  have hc₂ := trivialPointMap_comp (G := G) (F := F) (T := T) α t₂ n₂ hn₂ u₁
    (congrArg (trivialPointValues G F T w₂.fiber).obj hl₂)
  have hnat₁ := trivialPointMap_naturality (G := G) (F := F) (T := T) α ε₁
  let m : u₂ ⟶ (schemeActionLabelsMap G (T.map α.base)).obj u₁ := hu₂.to _
  have hnat₂' := functor_nat_eqToHom_generic (trivialPointValues G F T w₂.fiber) m
    ((schemeActionLabelsMap G (T.map t₂.base)).map m) hl₂
    (trivialPointMap G F T t₂ ((schemeActionLabelsMap G (T.map α.base)).obj u₁))
    (trivialPointMap G F T t₂ u₂)
    (trivialPointMap_naturality (G := G) (F := F) (T := T) t₂ m)
  have hf₁ : ((trivialPointValues G F T w₂.fiber).map
      ((schemeActionLabelsMap G (T.map α.base)).map ε₁)).base =
      eqToHom (trivialPointValues_base w₂.fiber ((schemeActionLabelsMap G (T.map α.base)).obj u₁)) ≫
        𝟙 u₁.base.base ≫
        eqToHom (trivialPointValues_base w₂.fiber
          ((schemeActionLabelsMap G (T.map α.base)).obj
            ((schemeActionLabelsMap G (T.map t₁.base)).obj u₁))).symm := by
    refine (pointValues_map_base_generic T w₂.fiber
      ((schemeActionLabelsMap G (T.map α.base)).map ε₁)).trans ?_
    rw [show ((schemeActionLabelsMap G (T.map α.base)).map ε₁).base.base = 𝟙 u₁.base.base from hε₁]
  have hb₁ := groth_comp_eqToHom_base_id
    ((trivialPointValues G F T w₂.fiber).map ((schemeActionLabelsMap G (T.map α.base)).map ε₁))
    (congrArg (trivialPointValues G F T w₂.fiber).obj (hl₁.trans hl₁₂))
    (trivialPointValues_base w₂.fiber ((schemeActionLabelsMap G (T.map α.base)).obj u₁))
    (trivialPointValues_base w₂.fiber ((schemeActionLabelsMap G (T.map α.base)).obj
      ((schemeActionLabelsMap G (T.map t₁.base)).obj u₁)))
    (trivialPointValues_base w₂.fiber ((schemeActionLabelsMap G (T.map n₂.base)).obj u₁))
    hf₁
  have hb₂ := groth_comp_eqToHom_base_vert
    (trivialPointMap G F T t₂ ((schemeActionLabelsMap G (T.map α.base)).obj u₁))
    (congrArg (trivialPointValues G F T w₂.fiber).obj hl₂)
    (trivialPointValues_base w₂.fiber ((schemeActionLabelsMap G (T.map α.base)).obj u₁))
    (trivialPointValues_base w₂.fiber ((schemeActionLabelsMap G (T.map t₂.base)).obj
      ((schemeActionLabelsMap G (T.map α.base)).obj u₁)))
    (trivialPointValues_base w₂.fiber ((schemeActionLabelsMap G (T.map n₂.base)).obj u₁))
    (trivialPointMap_base_eq T t₂ ((schemeActionLabelsMap G (T.map α.base)).obj u₁))
  have hmid := groth_cancel_initial_functor hF (trivialPointValues G F T w₂.fiber) hu₂ m
    ((schemeActionLabelsMap G (T.map α.base)).map ε₁) (hl₁.trans hl₁₂)
    ε₂ ((schemeActionLabelsMap G (T.map t₂.base)).map m ≫ eqToHom hl₂)
    (trivialPointMap G F T t₂ u₂)
    (trivialPointMap G F T t₂ ((schemeActionLabelsMap G (T.map α.base)).obj u₁) ≫
      eqToHom (congrArg (trivialPointValues G F T w₂.fiber).obj hl₂))
    ht₂ hnat₂' (hb₁.trans hb₂.symm)
  exact comp_natural_heq_generic
    (trivialPointMap G F T n₁ u₁) (trivialPointMap G F T n₂ u₁)
    (congrArg (trivialPointValues G F T w₂.fiber).obj hl₁₂)
    (trivialPointMap G F T t₁ u₁)
    (trivialPointMap G F T α ((schemeActionLabelsMap G (T.map t₁.base)).obj u₁))
    (congrArg (trivialPointValues G F T w₂.fiber).obj hl₁)
    (trivialPointMap G F T α u₁)
    (trivialPointMap G F T t₂ ((schemeActionLabelsMap G (T.map α.base)).obj u₁) ≫
      eqToHom (congrArg (trivialPointValues G F T w₂.fiber).obj hl₂))
    ((trivialPointValues G F T w₁.fiber).map ε₁)
    ((trivialPointValues G F T w₂.fiber).map ((schemeActionLabelsMap G (T.map α.base)).map ε₁))
    hc₁ hc₂ ht₁ hnat₁ hmid

private theorem translation_natural_aux (hF : ∀ V : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    {U U' : Over S} {ψ : Maps U} {ψ' : Maps U'}
    (t₁ : (⟨(trivialTorsorFunctor G).obj U, ψ⟩ : TotalMaps) ⟶ ⟨(trivialTorsorFunctor G).obj U, ψ⟩)
    (t₂ : (⟨(trivialTorsorFunctor G).obj U', ψ'⟩ : TotalMaps) ⟶ ⟨(trivialTorsorFunctor G).obj U', ψ'⟩)
    (α : (⟨(trivialTorsorFunctor G).obj U, ψ⟩ : TotalMaps) ⟶ ⟨(trivialTorsorFunctor G).obj U', ψ'⟩)
    (n₁ n₂ : (⟨(trivialTorsorFunctor G).obj U, ψ⟩ : TotalMaps) ⟶ ⟨(trivialTorsorFunctor G).obj U', ψ'⟩)
    (hn₁ : n₁ = t₁ ≫ α) (hn₂ : n₂ = α ≫ t₂)
    (hb : t₁.base ≫ α.base = α.base ≫ t₂.base)
    (ht₁ : SendsUnit t₁ (unit U) (𝟙 _) (𝟙 _))
    (ht₂ : SendsUnit t₂ (unit U') (𝟙 _) (𝟙 _)) : n₁ = n₂ := by
  have hnb : n₁.base = n₂.base :=
    (coGroth_comp_base_of_eq t₁ α n₁ hn₁).trans (hb.trans (coGroth_comp_base_of_eq α t₂ n₂ hn₂).symm)
  obtain ⟨ε₁, hε₁, he₁⟩ := (sendsUnit_iff _ _ _ _).mp ht₁
  obtain ⟨ε₂, _, he₂⟩ := (sendsUnit_iff _ _ _ _).mp ht₂
  rw [Category.id_comp] at he₁ he₂
  let x' := (trivialTorsorFunctor G).obj U'
  let _ : @IsFppfGTorsor S G.X x'.base ((torsorTotalSpace G).obj x').X _
      ((torsorTotalSpace G).obj x').mod x'.fiber.π := x'.fiber.isTorsor
  have hu₂ : Limits.IsInitial (unit U') :=
    torsorSectionIsInitialLabelledPoint G ((torsorTotalSpace G).obj x') x'.fiber.π
      ((trivialTorsorPointedFamily G).sec U') ((trivialTorsorPointedFamily G).sec_π U')
  refine trivialTorsorArrow_ext hF n₁ n₂ hnb ?_
  exact translation_natural_pointMap_generic hF (torsorTotalSpace G)
    t₁ t₂ α n₁ n₂ hn₁ hn₂ hnb (unit U) (unit U') hu₂ ε₁ hε₁ he₁ ε₂ he₂

/-- Any arrow between trivial torsors that sends the unit section to the pullback of the unit
section commutes with translations. -/
theorem translationArrow_natural (hF : ∀ V : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    {U U' : Over S} {ψ : Maps U} {ψ' : Maps U'}
    (α : (⟨(trivialTorsorFunctor G).obj U, ψ⟩ : TotalMaps) ⟶ ⟨(trivialTorsorFunctor G).obj U', ψ'⟩)
    (hα : (trivialTorsorPointedFamily G).sec U ≫ ((torsorTotalSpace G).map α.base).hom =
      α.base.base ≫ (trivialTorsorPointedFamily G).sec U')
    (g' : ((trivialTorsorFunctor G).obj U').base ⟶ G.X) :
    translationArrow hF ψ (α.base.base ≫ g') ≫ α = α ≫ translationArrow hF ψ' g' := by
  refine translation_natural_aux hF
    (translationArrow hF ψ (α.base.base ≫ g')) (translationArrow hF ψ' g') α
    (translationArrow hF ψ (α.base.base ≫ g') ≫ α) (α ≫ translationArrow hF ψ' g') rfl rfl ?_
    (translationArrow_sendsUnit hF ψ (α.base.base ≫ g'))
    (translationArrow_sendsUnit hF ψ' g')
  refine trivialTorsor_hom_ext _ _ ?_
  rw [(torsorTotalSpace G).map_comp, (torsorTotalSpace G).map_comp]
  change (trivialTorsorPointedFamily G).sec U ≫
      ((torsorTotalSpace G).map (translationArrow hF ψ (α.base.base ≫ g')).base).hom ≫
      ((torsorTotalSpace G).map α.base).hom =
    (trivialTorsorPointedFamily G).sec U ≫
      ((torsorTotalSpace G).map α.base).hom ≫
      ((torsorTotalSpace G).map (translationArrow hF ψ' g').base).hom
  rw [← Category.assoc, translationArrow_sec, IsModHom.map_smul, hα,
    ← Category.assoc, hα, Category.assoc, translationArrow_sec]
  rw [Hom.smul_def, Hom.smul_def, ← comp_lift_assoc]

end HodgeAtoms.Stack
