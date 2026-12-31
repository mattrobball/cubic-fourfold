module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.torsor_translation_twist
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullMap_fac
import HodgeAtoms.Nodes.«def».stack_layer.equivariant_unit_functor
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- If a morphism `m : a ⟶ b` in the total category of `quotientSlice G.X Point` intertwines
translations by `t_a` and `t_b`, then `t_a = m.base ≫ t_b`. -/
theorem torsorTranslation_eq_of_comm {S : Scheme.{u}} (G : Grp (Over S)) [IsCommMonObj G.X]
    {a b : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck}
    (m : a ⟶ b) (t_a : a.base ⟶ G.X) (t_b : b.base ⟶ G.X)
    (h : (Pseudofunctor.CoGrothendieck.ι (quotientSlice G.X (Over.mk (𝟙 S))) a.base).map
          (torsorTranslationIso G a.fiber t_a).hom ≫ m =
        m ≫ (Pseudofunctor.CoGrothendieck.ι (quotientSlice G.X (Over.mk (𝟙 S))) b.base).map
          (torsorTranslationIso G b.fiber t_b).hom) :
    t_a = m.base ≫ t_b := by
  let H := quotientSlice G.X (Over.mk (𝟙 S))
  let lhs : a ⟶ b :=
    (Pseudofunctor.CoGrothendieck.ι H a.base).map (torsorTranslationIso G a.fiber t_a).hom ≫ m
  have hbase : m.base = lhs.base := by
    change m.base = 𝟙 a.base ≫ m.base
    exact (Category.id_comp m.base).symm
  let : ModObj G.X a.fiber.E := a.fiber.act
  let : ModObj G.X b.fiber.E := b.fiber.act
  let Em : a.fiber.E ⟶ b.fiber.E := ((torsorTotalSpace G).map m).hom
  have : IsModHom G.X Em := ((torsorTotalSpace G).map m).isModHom
  have h1 : (a.fiber.π ≫ t_a) • Em = ((torsorTotalSpace G).map lhs).hom := by
    calc (a.fiber.π ≫ t_a) • Em
        = ((a.fiber.π ≫ t_a) • (𝟙 a.fiber.E)) ≫ Em := by
            rw [IsModHom.map_smul Em, Category.id_comp]
      _ = ((torsorTotalSpace G).map
            ((Pseudofunctor.CoGrothendieck.ι H a.base).map
              (torsorTranslationIso G a.fiber t_a).hom)).hom ≫ Em := by
            rw [torsorTotalSpace_map_iota, torsorTranslationIso_hom_u]
      _ = ((torsorTotalSpace G).map lhs).hom :=
            congrArg (fun k : (torsorTotalSpace G).obj a ⟶ (torsorTotalSpace G).obj b => k.hom)
              ((torsorTotalSpace G).map_comp
                ((Pseudofunctor.CoGrothendieck.ι H a.base).map
                  (torsorTranslationIso G a.fiber t_a).hom) m).symm
  have h2 : (a.fiber.π ≫ (m.base ≫ t_b)) • Em = ((torsorTotalSpace G).map lhs).hom := by
    calc (a.fiber.π ≫ (m.base ≫ t_b)) • Em
        = ((a.fiber.π ≫ m.base) ≫ t_b) • Em := by rw [Category.assoc]
      _ = ((Em ≫ b.fiber.π) ≫ t_b) • Em := by rw [← torsorTotalSpace_map_π m]
      _ = (Em ≫ (b.fiber.π ≫ t_b)) • Em := by rw [Category.assoc]
      _ = Em ≫ ((b.fiber.π ≫ t_b) • (𝟙 b.fiber.E)) := by
            rw [ModObj.comp_smul, Category.comp_id]
      _ = Em ≫ ((torsorTotalSpace G).map
            ((Pseudofunctor.CoGrothendieck.ι H b.base).map
              (torsorTranslationIso G b.fiber t_b).hom)).hom := by
            rw [torsorTotalSpace_map_iota, torsorTranslationIso_hom_u]
      _ = ((torsorTotalSpace G).map
            (m ≫ (Pseudofunctor.CoGrothendieck.ι H b.base).map
              (torsorTranslationIso G b.fiber t_b).hom)).hom := by
            rw [Functor.map_comp]
            rfl
      _ = ((torsorTotalSpace G).map lhs).hom := by
            exact congrArg (fun f => ((torsorTotalSpace G).map f).hom) h.symm
  exact (torsorMap_existsUnique_ratio G m lhs hbase).unique h1 h2

/-- Translating by the identity section produces the identity automorphism of `F`. -/
theorem sliceQuotientTranslationIso_one {S : Scheme.{u}} (G : Grp (Over S)) [IsCommMonObj G.X]
    {K : SchPseudofunctor.{u}}
    (F : K ⟶ sliceExtension (quotientSlice G.X (Over.mk (𝟙 S))))
    (h : ∀ (V : Scheme.{u}), K.obj ⟨op V⟩ → (V ⟶ G.X.left))
    (h_hom : ∀ (V : Scheme.{u}) {x y : K.obj ⟨op V⟩}, (x ⟶ y) → h V x = h V y)
    (h_pull : ∀ {V' V : Scheme.{u}} (f : V' ⟶ V) (x : K.obj ⟨op V⟩),
      h V' ((K.map f.op.toLoc).toFunctor.obj x) = f ≫ h V x)
    (h_over : ∀ (V : Scheme.{u}) (x : K.obj ⟨op V⟩),
      h V x ≫ G.X.hom = SliceExtension.g ((F.app ⟨op V⟩).toFunctor.obj x))
    (hone : ∀ (V : Scheme.{u}) (x : K.obj ⟨op V⟩),
      h V x = (1 : Over.mk (SliceExtension.g ((F.app ⟨op V⟩).toFunctor.obj x)) ⟶ G.X).left) :
    sliceQuotientTranslationIso G F h h_hom h_pull h_over = Iso.refl F := by
  let H := quotientSlice G.X (Over.mk (𝟙 S))
  apply Iso.ext
  ext V x
  rcases V with ⟨⟨V⟩⟩
  apply Functor.Fiber.hom_ext
  change (((sliceQuotientTranslationIso G F h h_hom h_pull h_over).hom.as.app ⟨op V⟩).toNatTrans.app x).1 =
    𝟙 ((F.app ⟨op V⟩).toFunctor.obj x).1
  rw [sliceQuotientTranslationIso_app_hom]
  let a : (totalProj H).Fiber V := (F.app ⟨op V⟩).toFunctor.obj x
  let e : a.1.base ⟶ Over.mk (SliceExtension.g a) :=
    Over.homMk (eqToHom a.2) (eqToHom_comp_sliceExtension_g a)
  let u : a.1.base ⟶ G.X := Over.homMk (eqToHom a.2 ≫ h V x) (by
    change (eqToHom a.2 ≫ h V x) ≫ G.X.hom = a.1.base.hom
    rw [Category.assoc, h_over V x, eqToHom_comp_sliceExtension_g a])
  have hu : u = 1 := by
    have hu_e : u = e ≫ (1 : Over.mk (SliceExtension.g a) ⟶ G.X) := by
      apply Over.OverMorphism.ext
      change eqToHom a.2 ≫ h V x = eqToHom a.2 ≫ _
      rw [hone V x]
    rw [hu_e, MonObj.comp_one]
  apply torsorTotalSpace_map_injective G
  · rfl
  · let : ModObj G.X a.1.fiber.E := a.1.fiber.act
    rw [torsorTotalSpace_map_iota, torsorTranslationIso_hom_u]
    change (a.1.fiber.π ≫ u) • (𝟙 a.1.fiber.E) = ((torsorTotalSpace G).map (𝟙 a.1)).hom
    rw [hu, MonObj.comp_one, one_smul, CategoryTheory.Functor.map_id]
    rfl

/-- Composing two `sliceQuotientTranslationIso`s multiplies their translating sections. -/
theorem sliceQuotientTranslationIso_comp {S : Scheme.{u}} (G : Grp (Over S)) [IsCommMonObj G.X]
    {K : SchPseudofunctor.{u}}
    (F : K ⟶ sliceExtension (quotientSlice G.X (Over.mk (𝟙 S))))
    (h₁ h₂ h₃ : ∀ (V : Scheme.{u}), K.obj ⟨op V⟩ → (V ⟶ G.X.left))
    (h₁_hom : ∀ (V : Scheme.{u}) {x y : K.obj ⟨op V⟩}, (x ⟶ y) → h₁ V x = h₁ V y)
    (h₁_pull : ∀ {V' V : Scheme.{u}} (f : V' ⟶ V) (x : K.obj ⟨op V⟩),
      h₁ V' ((K.map f.op.toLoc).toFunctor.obj x) = f ≫ h₁ V x)
    (h₁_over : ∀ (V : Scheme.{u}) (x : K.obj ⟨op V⟩),
      h₁ V x ≫ G.X.hom = SliceExtension.g ((F.app ⟨op V⟩).toFunctor.obj x))
    (h₂_hom : ∀ (V : Scheme.{u}) {x y : K.obj ⟨op V⟩}, (x ⟶ y) → h₂ V x = h₂ V y)
    (h₂_pull : ∀ {V' V : Scheme.{u}} (f : V' ⟶ V) (x : K.obj ⟨op V⟩),
      h₂ V' ((K.map f.op.toLoc).toFunctor.obj x) = f ≫ h₂ V x)
    (h₂_over : ∀ (V : Scheme.{u}) (x : K.obj ⟨op V⟩),
      h₂ V x ≫ G.X.hom = SliceExtension.g ((F.app ⟨op V⟩).toFunctor.obj x))
    (h₃_hom : ∀ (V : Scheme.{u}) {x y : K.obj ⟨op V⟩}, (x ⟶ y) → h₃ V x = h₃ V y)
    (h₃_pull : ∀ {V' V : Scheme.{u}} (f : V' ⟶ V) (x : K.obj ⟨op V⟩),
      h₃ V' ((K.map f.op.toLoc).toFunctor.obj x) = f ≫ h₃ V x)
    (h₃_over : ∀ (V : Scheme.{u}) (x : K.obj ⟨op V⟩),
      h₃ V x ≫ G.X.hom = SliceExtension.g ((F.app ⟨op V⟩).toFunctor.obj x))
    (hmul : ∀ (V : Scheme.{u}) (x : K.obj ⟨op V⟩),
      (Over.homMk (h₁ V x) (h₁_over V x) * Over.homMk (h₂ V x) (h₂_over V x) :
        Over.mk (SliceExtension.g ((F.app ⟨op V⟩).toFunctor.obj x)) ⟶ G.X).left = h₃ V x) :
    sliceQuotientTranslationIso G F h₁ h₁_hom h₁_pull h₁_over ≪≫
        sliceQuotientTranslationIso G F h₂ h₂_hom h₂_pull h₂_over =
      sliceQuotientTranslationIso G F h₃ h₃_hom h₃_pull h₃_over := by
  let H := quotientSlice G.X (Over.mk (𝟙 S))
  apply Iso.ext
  ext V x
  rcases V with ⟨⟨V⟩⟩
  apply Functor.Fiber.hom_ext
  change (((sliceQuotientTranslationIso G F h₁ h₁_hom h₁_pull h₁_over).hom.as.app ⟨op V⟩).toNatTrans.app x).1 ≫
      (((sliceQuotientTranslationIso G F h₂ h₂_hom h₂_pull h₂_over).hom.as.app ⟨op V⟩).toNatTrans.app x).1 =
    (((sliceQuotientTranslationIso G F h₃ h₃_hom h₃_pull h₃_over).hom.as.app ⟨op V⟩).toNatTrans.app x).1
  rw [sliceQuotientTranslationIso_app_hom, sliceQuotientTranslationIso_app_hom,
    sliceQuotientTranslationIso_app_hom]
  let a : (totalProj H).Fiber V := (F.app ⟨op V⟩).toFunctor.obj x
  let e : a.1.base ⟶ Over.mk (SliceExtension.g a) :=
    Over.homMk (eqToHom a.2) (eqToHom_comp_sliceExtension_g a)
  let u₁ : a.1.base ⟶ G.X := Over.homMk (eqToHom a.2 ≫ h₁ V x) (by
    change (eqToHom a.2 ≫ h₁ V x) ≫ G.X.hom = a.1.base.hom
    rw [Category.assoc, h₁_over V x, eqToHom_comp_sliceExtension_g a])
  let u₂ : a.1.base ⟶ G.X := Over.homMk (eqToHom a.2 ≫ h₂ V x) (by
    change (eqToHom a.2 ≫ h₂ V x) ≫ G.X.hom = a.1.base.hom
    rw [Category.assoc, h₂_over V x, eqToHom_comp_sliceExtension_g a])
  let u₃ : a.1.base ⟶ G.X := Over.homMk (eqToHom a.2 ≫ h₃ V x) (by
    change (eqToHom a.2 ≫ h₃ V x) ≫ G.X.hom = a.1.base.hom
    rw [Category.assoc, h₃_over V x, eqToHom_comp_sliceExtension_g a])
  have hu : u₁ * u₂ = u₃ := by
    have hu₁ : u₁ = e ≫ Over.homMk (h₁ V x) (h₁_over V x) := Over.OverMorphism.ext rfl
    have hu₂ : u₂ = e ≫ Over.homMk (h₂ V x) (h₂_over V x) := Over.OverMorphism.ext rfl
    rw [hu₁, hu₂, ← MonObj.comp_mul]
    apply Over.OverMorphism.ext
    exact congrArg (eqToHom a.2 ≫ ·) (hmul V x)
  apply torsorTotalSpace_map_injective G
  · change 𝟙 a.1.base ≫ 𝟙 a.1.base = 𝟙 a.1.base
    exact Category.id_comp _
  · let : ModObj G.X a.1.fiber.E := a.1.fiber.act
    rw [CategoryTheory.Functor.map_comp]
    change ((torsorTotalSpace G).map
        ((Pseudofunctor.CoGrothendieck.ι H a.1.base).map (torsorTranslationIso G a.1.fiber u₁).hom)).hom ≫
      ((torsorTotalSpace G).map
        ((Pseudofunctor.CoGrothendieck.ι H a.1.base).map (torsorTranslationIso G a.1.fiber u₂).hom)).hom =
      ((torsorTotalSpace G).map
        ((Pseudofunctor.CoGrothendieck.ι H a.1.base).map (torsorTranslationIso G a.1.fiber u₃).hom)).hom
    rw [torsorTotalSpace_map_iota, torsorTotalSpace_map_iota, torsorTotalSpace_map_iota,
      torsorTranslationIso_hom_u, torsorTranslationIso_hom_u, torsorTranslationIso_hom_u]
    have hcomp : ∀ (x : QuotientStackObj G.X (Over.mk (𝟙 S)) a.1.base) (s₁ s₂ : a.1.base ⟶ G.X),
        letI : ModObj G.X x.E := x.act
        ((x.π ≫ s₁) • (𝟙 x.E)) ≫ ((x.π ≫ s₂) • (𝟙 x.E)) = (x.π ≫ (s₂ * s₁)) • (𝟙 x.E) := by
      intro x s₁ s₂
      let : ModObj G.X x.E := x.act
      have hπ : ((x.π ≫ s₁) • (𝟙 x.E)) ≫ x.π = x.π := by
        rw [Hom.smul_def, Category.assoc, x.isTorsor.actOver, lift_snd_assoc, Category.id_comp]
      rw [ModObj.comp_smul, ← Category.assoc, hπ, Category.comp_id, ← mul_smul, ← MonObj.comp_mul]
    rw [hcomp a.1.fiber u₁ u₂, mul_comm u₂ u₁, hu]

/-- Naturality of an automorphism of a strong transformation into `sliceExtension H` along a
morphism of test schemes, expressed on underlying morphisms in the total category. -/
theorem sliceExtension_aut_naturality_val {S : Scheme.{u}}
    {H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {K : SchPseudofunctor.{u}} {F : K ⟶ sliceExtension H} (α : F ≅ F)
    {V' V : Scheme.{u}} (f : V' ⟶ V) (x : K.obj ⟨op V⟩) :
    let x' : K.obj ⟨op V'⟩ := (K.map f.op.toLoc).toFunctor.obj x
    let a : (totalProj H).Fiber V := (F.app ⟨op V⟩).toFunctor.obj x
    let b : (totalProj H).Fiber V' := (F.app ⟨op V'⟩).toFunctor.obj x'
    let pa : (totalProj H).Fiber V' := (SliceExtension.pull f).obj a
    let natx : b ⟶ pa := (F.naturality f.op.toLoc).hom.toNatTrans.app x
    ((α.hom.as.app ⟨op V'⟩).toNatTrans.app x').1 ≫ natx.1 =
      natx.1 ≫ ((SliceExtension.pull f).map ((α.hom.as.app ⟨op V⟩).toNatTrans.app x)).1 := by
  have h := congrArg (fun m => m.toNatTrans.app x) (α.hom.as.naturality f.op.toLoc)
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] at h
  exact congrArg Subtype.val h

/-- Every automorphism `α : F ≅ F` of a morphism into `BG = sliceExtension (quotientSlice G.X Point)`
is `sliceQuotientTranslationIso` for a natural `G`-valued family on `K`. -/
theorem exists_sliceQuotientTranslationIso_of_aut {S : Scheme.{u}} (G : Grp (Over S))
    [IsCommMonObj G.X] {K : SchPseudofunctor.{u}}
    (F : K ⟶ sliceExtension (quotientSlice G.X (Over.mk (𝟙 S))))
    (α : F ≅ F) :
    ∃ (h : ∀ (V : Scheme.{u}), K.obj ⟨op V⟩ → (V ⟶ G.X.left))
      (h_hom : ∀ (V : Scheme.{u}) {x y : K.obj ⟨op V⟩}, (x ⟶ y) → h V x = h V y)
      (h_pull : ∀ {V' V : Scheme.{u}} (f : V' ⟶ V) (x : K.obj ⟨op V⟩),
        h V' ((K.map f.op.toLoc).toFunctor.obj x) = f ≫ h V x)
      (h_over : ∀ (V : Scheme.{u}) (x : K.obj ⟨op V⟩),
        h V x ≫ G.X.hom = SliceExtension.g ((F.app ⟨op V⟩).toFunctor.obj x)),
      α = sliceQuotientTranslationIso G F h h_hom h_pull h_over := by
  let H := quotientSlice G.X (Over.mk (𝟙 S))
  have hex (V : Scheme.{u}) (x : K.obj ⟨op V⟩) :
      ∃ t : ((F.app ⟨op V⟩).toFunctor.obj x).1.base ⟶ G.X,
        ((α.hom.as.app ⟨op V⟩).toNatTrans.app x).1 =
          (Pseudofunctor.CoGrothendieck.ι H ((F.app ⟨op V⟩).toFunctor.obj x).1.base).map
            (torsorTranslationIso G ((F.app ⟨op V⟩).toFunctor.obj x).1.fiber t).hom := by
    let a : (totalProj H).Fiber V := (F.app ⟨op V⟩).toFunctor.obj x
    let φ : a ⟶ a := (α.hom.as.app ⟨op V⟩).toNatTrans.app x
    have hbase : (𝟙 a.1 : a.1 ⟶ a.1).base = φ.1.base := by
      apply Over.OverMorphism.ext
      have := φ.2
      have hfac : φ.1.base.left = eqToHom a.2 ≫ 𝟙 V ≫ eqToHom a.2.symm :=
        IsHomLift.fac' (totalProj H) (𝟙 V) φ.1
      change 𝟙 a.1.base.left = φ.1.base.left
      rw [hfac, Category.id_comp, eqToHom_trans, eqToHom_refl]
      rfl
    obtain ⟨t, ht, -⟩ := torsorMap_existsUnique_ratio G (𝟙 a.1) φ.1 hbase
    refine ⟨t, ?_⟩
    apply torsorTotalSpace_map_injective G
    · exact hbase.symm
    · let : ModObj G.X a.1.fiber.E := a.1.fiber.act
      rw [torsorTotalSpace_map_iota, torsorTranslationIso_hom_u]
      have hid : ((torsorTotalSpace G).map (𝟙 a.1)).hom = 𝟙 a.1.fiber.E := by
        rw [CategoryTheory.Functor.map_id]
        rfl
      rw [← hid]
      exact ht.symm
  choose t ht using hex
  let h (V : Scheme.{u}) (x : K.obj ⟨op V⟩) : V ⟶ G.X.left :=
    eqToHom ((F.app ⟨op V⟩).toFunctor.obj x).2.symm ≫ (t V x).left
  have h_over : ∀ (V : Scheme.{u}) (x : K.obj ⟨op V⟩),
      h V x ≫ G.X.hom = SliceExtension.g ((F.app ⟨op V⟩).toFunctor.obj x) := by
    intro V x
    let a : (totalProj H).Fiber V := (F.app ⟨op V⟩).toFunctor.obj x
    change (eqToHom a.2.symm ≫ (t V x).left) ≫ G.X.hom = SliceExtension.g a
    rw [Category.assoc, Over.w (t V x), ← eqToHom_comp_sliceExtension_g a,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have h_hom : ∀ (V : Scheme.{u}) {x y : K.obj ⟨op V⟩}, (x ⟶ y) → h V x = h V y := by
    intro V x y u
    let a : (totalProj H).Fiber V := (F.app ⟨op V⟩).toFunctor.obj x
    let b : (totalProj H).Fiber V := (F.app ⟨op V⟩).toFunctor.obj y
    let m : a ⟶ b := (F.app ⟨op V⟩).toFunctor.map u
    have hnat : ((α.hom.as.app ⟨op V⟩).toNatTrans.app x).1 ≫ m.1 =
        m.1 ≫ ((α.hom.as.app ⟨op V⟩).toNatTrans.app y).1 :=
      (congrArg Subtype.val ((α.hom.as.app ⟨op V⟩).toNatTrans.naturality u)).symm
    rw [ht V x, ht V y] at hnat
    have hteq : t V x = m.1.base ≫ t V y := torsorTranslation_eq_of_comm G m.1 (t V x) (t V y) hnat
    have := m.2
    have hfac : m.1.base.left = eqToHom a.2 ≫ 𝟙 V ≫ eqToHom b.2.symm :=
      IsHomLift.fac' (totalProj H) (𝟙 V) m.1
    change eqToHom a.2.symm ≫ (t V x).left = eqToHom b.2.symm ≫ (t V y).left
    rw [congrArg Over.Hom.left hteq]
    change eqToHom a.2.symm ≫ m.1.base.left ≫ (t V y).left = eqToHom b.2.symm ≫ (t V y).left
    rw [hfac]
    simp only [Category.id_comp, Category.assoc, eqToHom_trans_assoc]
  have h_pull : ∀ {V' V : Scheme.{u}} (f : V' ⟶ V) (x : K.obj ⟨op V⟩),
      h V' ((K.map f.op.toLoc).toFunctor.obj x) = f ≫ h V x := by
    intro V' V f x
    let a : (totalProj H).Fiber V := (F.app ⟨op V⟩).toFunctor.obj x
    let x' : K.obj ⟨op V'⟩ := (K.map f.op.toLoc).toFunctor.obj x
    let b : (totalProj H).Fiber V' := (F.app ⟨op V'⟩).toFunctor.obj x'
    let pa : (totalProj H).Fiber V' := (SliceExtension.pull f).obj a
    let natx : b ⟶ pa := (F.naturality f.op.toLoc).hom.toNatTrans.app x
    let cLift : pa.1 ⟶ a.1 :=
      let g_a : Over.mk (f ≫ SliceExtension.g a) ⟶ Over.mk (SliceExtension.g a) :=
        Over.homMk f rfl
      let xa : H.obj ⟨op (Over.mk (SliceExtension.g a))⟩ := (SliceExtension.base_eq a).symm ▸ a.1.fiber
      let d := Pseudofunctor.CoGrothendieck.domainCartesianLift xa g_a
      Eq.mp (congrArg (fun z => d ⟶ Subtype.val z) (SliceExtension.mk_eta a))
        (Pseudofunctor.CoGrothendieck.cartesianLift xa g_a)
    have hsc : (totalProj H).IsStronglyCartesian f cLift :=
      SliceExtension.cart_isStronglyCartesian f a
    have hnat_f : ((α.hom.as.app ⟨op V'⟩).toNatTrans.app x').1 ≫ natx.1 =
        natx.1 ≫ ((SliceExtension.pull f).map ((α.hom.as.app ⟨op V⟩).toNatTrans.app x)).1 :=
      sliceExtension_aut_naturality_val α f x
    have hcomm : ((α.hom.as.app ⟨op V'⟩).toNatTrans.app x').1 ≫ (natx.1 ≫ cLift) =
        (natx.1 ≫ cLift) ≫ ((α.hom.as.app ⟨op V⟩).toNatTrans.app x).1 := by
      rw [← Category.assoc, hnat_f, Category.assoc, SliceExtension.pullMap_fac f, Category.assoc]
    rw [ht V' x', ht V x] at hcomm
    have hteq : t V' x' = (natx.1 ≫ cLift).base ≫ t V x :=
      torsorTranslation_eq_of_comm G (natx.1 ≫ cLift) (t V' x') (t V x) hcomm
    have hcomp_lift : (totalProj H).IsHomLift f (natx.1 ≫ cLift) := by
      have := natx.2
      have := hsc.toIsHomLift
      exact IsHomLift.comp_lift_id_left (totalProj H) f cLift natx.1
    have hbf : (natx.1 ≫ cLift).base.left = eqToHom b.2 ≫ f ≫ eqToHom a.2.symm :=
      IsHomLift.fac' (totalProj H) f (natx.1 ≫ cLift)
    change eqToHom b.2.symm ≫ (t V' x').left = f ≫ eqToHom a.2.symm ≫ (t V x).left
    rw [congrArg Over.Hom.left hteq]
    change eqToHom b.2.symm ≫ (natx.1 ≫ cLift).base.left ≫ (t V x).left =
      f ≫ eqToHom a.2.symm ≫ (t V x).left
    rw [hbf]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  refine ⟨h, h_hom, h_pull, h_over, ?_⟩
  apply Iso.ext
  ext V x
  rcases V with ⟨⟨V⟩⟩
  apply Functor.Fiber.hom_ext
  change ((α.hom.as.app ⟨op V⟩).toNatTrans.app x).1 =
    (((sliceQuotientTranslationIso G F h h_hom h_pull h_over).hom.as.app ⟨op V⟩).toNatTrans.app x).1
  rw [sliceQuotientTranslationIso_app_hom, ht V x]
  congr 3
  apply Over.OverMorphism.ext
  let a : (totalProj H).Fiber V := (F.app ⟨op V⟩).toFunctor.obj x
  change (t V x).left = eqToHom a.2 ≫ eqToHom a.2.symm ≫ (t V x).left
  rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

end HodgeAtoms.Stack
