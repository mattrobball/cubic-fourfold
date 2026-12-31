module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.StackActionQuotientTotal
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdHelpers
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImage
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

namespace Stack

universe u u₁ u₂ v₁ v₂

set_option backward.isDefEq.respectTransparency false in
/-- Reversing fibres of a morphism in the CoGrothendieck construction along a composite strong
transformation agrees with reversing the image under the second factor of the image under the
first. -/
theorem coGrothendieck_reverse_precomp_eq {C : Type u₁} [Category.{v₁} C]
    {P Q Z : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v₂, u₂}}
    {t t' : P.CoGrothendieck}
    (hZ : ∀ X : LocallyDiscrete Cᵒᵖ, IsGroupoid (Z.obj X))
    (dX : P ⟶ Q) (d : Q ⟶ Z) (m : t ⟶ t') :
    ({ base := ((Pseudofunctor.CoGrothendieck.map (dX ≫ d)).map m).base.op,
       fiber := groupoidInv (hZ ⟨op ((Pseudofunctor.CoGrothendieck.map (dX ≫ d)).obj t).base⟩)
         ((Pseudofunctor.CoGrothendieck.map (dX ≫ d)).map m).fiber } :
      (⟨op ((Pseudofunctor.CoGrothendieck.map (dX ≫ d)).obj t').base,
        ((Pseudofunctor.CoGrothendieck.map (dX ≫ d)).obj t').fiber⟩ :
          Pseudofunctor.Grothendieck Z) ⟶
      (⟨op ((Pseudofunctor.CoGrothendieck.map (dX ≫ d)).obj t).base,
        ((Pseudofunctor.CoGrothendieck.map (dX ≫ d)).obj t).fiber⟩ :
          Pseudofunctor.Grothendieck Z)) =
    ({ base := ((Pseudofunctor.CoGrothendieck.map d).map
          ((Pseudofunctor.CoGrothendieck.map dX).map m)).base.op,
       fiber := groupoidInv
         (hZ ⟨op ((Pseudofunctor.CoGrothendieck.map d).obj
           ((Pseudofunctor.CoGrothendieck.map dX).obj t)).base⟩)
         ((Pseudofunctor.CoGrothendieck.map d).map
           ((Pseudofunctor.CoGrothendieck.map dX).map m)).fiber } :
      (⟨op ((Pseudofunctor.CoGrothendieck.map d).obj
          ((Pseudofunctor.CoGrothendieck.map dX).obj t')).base,
        ((Pseudofunctor.CoGrothendieck.map d).obj
          ((Pseudofunctor.CoGrothendieck.map dX).obj t')).fiber⟩ :
          Pseudofunctor.Grothendieck Z) ⟶
      (⟨op ((Pseudofunctor.CoGrothendieck.map d).obj
          ((Pseudofunctor.CoGrothendieck.map dX).obj t)).base,
        ((Pseudofunctor.CoGrothendieck.map d).obj
          ((Pseudofunctor.CoGrothendieck.map dX).obj t)).fiber⟩ :
          Pseudofunctor.Grothendieck Z)) := by
  refine grothHom_ext rfl ?_
  have hfib : ∀ {a b : Z.CoGrothendieck} {f g : a ⟶ b}, f = g → HEq f.fiber g.fiber := by
    rintro _ _ f _ rfl
    exact HEq.rfl
  have h2 : (Pseudofunctor.CoGrothendieck.map (dX ≫ d)).map m =
      (Pseudofunctor.CoGrothendieck.map d).map ((Pseudofunctor.CoGrothendieck.map dX).map m) :=
    (Functor.congr_hom (Pseudofunctor.CoGrothendieck.map_comp_eq dX d) m).trans
      ((Category.id_comp _).trans (Category.comp_id _))
  have hmap : ((Pseudofunctor.CoGrothendieck.map (dX ≫ d)).map m).fiber =
      ((Pseudofunctor.CoGrothendieck.map d).map
        ((Pseudofunctor.CoGrothendieck.map dX).map m)).fiber :=
    eq_of_heq (hfib h2)
  exact heq_of_eq (congrArg (groupoidInv (hZ ⟨op t.base⟩)) hmap)

/-- Functoriality of `schemeActionLabelsMap` on objects under composition of equivariant maps. -/
theorem schemeActionLabelsMap_comp_obj {S : Scheme.{u}} (G : Grp (Over S))
    {Q R T : Mod (Over S) G.X} (a : Q ⟶ R) (b : R ⟶ T)
    (l : SchemeActionLabels G Q) :
    (schemeActionLabelsMap G (a ≫ b)).obj l =
      (schemeActionLabelsMap G b).obj ((schemeActionLabelsMap G a).obj l) := by
  rcases l with ⟨lb, ⟨⟨s⟩⟩⟩
  let s' : lb.base.unop ⟶ Q.X := s
  change (⟨lb, ⟨⟨s' ≫ (a.hom ≫ b.hom)⟩⟩⟩ : SchemeActionLabels G T) =
    ⟨lb, ⟨⟨(s' ≫ a.hom) ≫ b.hom⟩⟩⟩
  rw [Category.assoc]

/-- Naturality of the fibre inclusion of a morphism into a precomposed equivariant map,
stated over free `G`-schemes so the kernel never unfolds `StackActionQuotientTotal`. -/
private theorem precomp_fiber_naturality {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    {Q R : Mod (Over S) G.X} (g : Q ⟶ R)
    {P₁ : CoherentEquivariantMaps G A Q} {P₂ : CoherentEquivariantMaps G A R}
    (φ : P₁ ⟶ (coherentEquivariantMapsPrecomp G A g).obj P₂)
    {l l' : SchemeActionLabels G Q} (a : l ⟶ l') :
    P₁.val.map a ≫ (Functor.Fiber.fiberInclusion.map φ).app l' =
      (Functor.Fiber.fiberInclusion.map φ).app l ≫
        P₂.val.map ((schemeActionLabelsMap G g).map a) :=
  (Functor.Fiber.fiberInclusion.map φ).naturality a

/-- The fibre component of a morphism in `StackActionQuotientTotal`, with its codomain typed
directly via `schemeActionLabelsMap` so callers never unfold the pullback pseudofunctor. -/
noncomputable def totalFiberApp {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    {x y : StackActionQuotientTotal G A} (u : x ⟶ y)
    (l : SchemeActionLabels G ((torsorTotalSpace G).obj x.base)) :
    x.fiber.val.obj l ⟶
      y.fiber.val.obj ((schemeActionLabelsMap G ((torsorTotalSpace G).map u.base)).obj l) :=
  (Functor.Fiber.fiberInclusion.map u.fiber).app l

/-- `totalFiberApp` is natural in morphisms of labelled points. -/
theorem totalFiberApp_naturality {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    {x y : StackActionQuotientTotal G A} (u : x ⟶ y)
    {l l' : SchemeActionLabels G ((torsorTotalSpace G).obj x.base)} (a : l ⟶ l') :
    x.fiber.val.map a ≫ totalFiberApp G u l' =
      totalFiberApp G u l ≫
        y.fiber.val.map ((schemeActionLabelsMap G ((torsorTotalSpace G).map u.base)).map a) :=
  precomp_fiber_naturality G ((torsorTotalSpace G).map u.base) u.fiber a

/-- Every `totalFiberApp` has base morphism equal to an equality transport. -/
theorem totalFiberApp_base_eq {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    {y y' : StackActionQuotientTotal G A} (u : y ⟶ y')
    (l : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)) :
    ∃ h, (totalFiberApp G u l).base = eqToHom h := by
  have hfac := @CategoryTheory.IsHomLift.fac' _ _ _ _ _ _ _ _ _ _ _ u.fiber.property
  have happ := congrArg (fun τ => τ.app l) hfac
  dsimp only [NatTrans.comp_app, Functor.whiskerRight_app, NatTrans.id_app] at happ
  rw [eqToHom_app, eqToHom_app, Category.id_comp, eqToHom_trans] at happ
  exact ⟨_, happ⟩

/-- An isomorphism in `StackActionQuotientTotal` has invertible `totalFiberApp` at every labelled
point. -/
theorem totalFiberApp_isIso {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    {y y' : StackActionQuotientTotal G A} (u : y ⟶ y') [IsIso u]
    (l : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)) :
    IsIso (totalFiberApp G u l) := by
  have h1 : IsIso (C := CoherentEquivariantMaps G A ((torsorTotalSpace G).obj y.base)) u.fiber :=
    Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.isIso_fiber_of_isIso u
  have : IsIso (Functor.Fiber.fiberInclusion.map u.fiber) :=
    Functor.map_isIso Functor.Fiber.fiberInclusion u.fiber
  exact NatIso.isIso_app_of_isIso (Functor.Fiber.fiberInclusion.map u.fiber) l

/-- The inverse of `totalFiberApp` for an isomorphism in `StackActionQuotientTotal` has base
morphism equal to an equality transport. -/
theorem totalFiberApp_inv_base_eq {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    {y y' : StackActionQuotientTotal G A} (u : y ⟶ y') [IsIso u]
    (l : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)) :
    letI := totalFiberApp_isIso G u l
    ∃ h, (inv (totalFiberApp G u l)).base = eqToHom h := by
  have := totalFiberApp_isIso G u l
  let g := totalFiberApp G u l
  obtain ⟨h, hh⟩ := totalFiberApp_base_eq G u l
  refine ⟨h.symm, ?_⟩
  have h1 : (inv g).base ≫ g.base = 𝟙 _ := by
    have := congrArg Pseudofunctor.Grothendieck.Hom.base (IsIso.inv_hom_id g)
    simpa only [Pseudofunctor.Grothendieck.categoryStruct_comp_base,
      Pseudofunctor.Grothendieck.categoryStruct_id_base] using this
  rw [hh] at h1
  have h2 := congrArg (· ≫ eqToHom h.symm) h1
  simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, Category.id_comp] using h2

set_option backward.isDefEq.respectTransparency false in
/-- The inverse composition comparison of a functor into `Cat` composed with the identity
pseudofunctor evaluates to an equality transport on objects. -/
private theorem functorToIdCat_mapComp_inv_app {D : Type (u + 1)} [Category.{u} D]
    (K : Dᵒᵖ ⥤ Cat.{u + 1, u + 1}) {x y z : D} (f : x ⟶ y) (g : y ⟶ z)
    (X : K.obj (op z)) :
    ∃ h, (((K.toPseudofunctor.comp (𝟭 Cat.{u + 1, u + 1}).toPseudofunctor').mapComp
      g.op.toLoc f.op.toLoc).inv.toNatTrans.app X) = eqToHom h := by
  have hIsoInv : ∀ {C : Type (u + 1)} [Category.{u + 1} C] {X Y : C}
      (i : X ≅ Y) (e : X = Y), i.hom = eqToHom e → i.inv = eqToHom e.symm := by
    rintro C _ X _ i rfl h
    rw [eqToHom_refl] at h ⊢
    calc
      i.inv = 𝟙 X ≫ i.inv := (Category.id_comp _).symm
      _ = i.hom ≫ i.inv := by rw [h]
      _ = 𝟙 X := i.hom_inv_id
  have hhom : ((K.toPseudofunctor.comp (𝟭 Cat.{u + 1, u + 1}).toPseudofunctor').mapComp
      g.op.toLoc f.op.toLoc).hom =
    eqToHom (congrArg (𝟭 Cat.{u + 1, u + 1}).toPseudofunctor'.map
      (congrArg Quiver.Hom.toLoc (K.map_comp g.op f.op))) ≫
    ((𝟭 Cat.{u + 1, u + 1}).toPseudofunctor'.mapComp
      ⟨K.map g.op⟩ ⟨K.map f.op⟩).hom := by
    change (𝟭 Cat.{u + 1, u + 1}).toPseudofunctor'.map₂
        (eqToHom (congrArg Quiver.Hom.toLoc (K.map_comp g.op f.op))) ≫
      ((𝟭 Cat.{u + 1, u + 1}).toPseudofunctor'.mapComp
        ⟨K.map g.op⟩ ⟨K.map f.op⟩).hom = _
    rw [PrelaxFunctor.map₂_eqToHom]
  have hhom_eq : ∃ e,
      ((K.toPseudofunctor.comp (𝟭 Cat.{u + 1, u + 1}).toPseudofunctor').mapComp
        g.op.toLoc f.op.toLoc).hom = eqToHom e := by
    rw [hhom, Functor.toPseudofunctor'_mapComp, eqToIso.hom, eqToHom_trans]
    exact ⟨_, rfl⟩
  obtain ⟨e, he⟩ := hhom_eq
  have hinv := hIsoInv
    ((K.toPseudofunctor.comp (𝟭 Cat.{u + 1, u + 1}).toPseudofunctor').mapComp
      g.op.toLoc f.op.toLoc) e he
  rw [hinv, Cat.Hom₂.eqToHom_toNatTrans, eqToHom_app]
  exact ⟨_, rfl⟩

/-- Evaluating the fibre inclusion of `coherentEquivariantMapsPrecomp` on a morphism at a labelled
point evaluates the original morphism at the pushed-forward labelled point. -/
private theorem precomp_map_fiber_app {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    {Q R : Mod (Over S) G.X} (a : Q ⟶ R)
    {P₁ P₂ : CoherentEquivariantMaps G A R} (φ : P₁ ⟶ P₂)
    (l : SchemeActionLabels G Q) :
    (Functor.Fiber.fiberInclusion.map ((coherentEquivariantMapsPrecomp G A a).map φ)).app l =
      (Functor.Fiber.fiberInclusion.map φ).app ((schemeActionLabelsMap G a).obj l) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Evaluating `totalFiberApp` on a composite morphism in `StackActionQuotientTotal` is
heterogeneously equal to composing `totalFiberApp` of the factors. -/
theorem totalFiberApp_comp {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    {x y z : StackActionQuotientTotal G A} (u : x ⟶ y) (v : y ⟶ z)
    (l : SchemeActionLabels G ((torsorTotalSpace G).obj x.base)) :
    HEq (totalFiberApp G (u ≫ v) l)
      (totalFiberApp G u l ≫
        totalFiberApp G v ((schemeActionLabelsMap G ((torsorTotalSpace G).map u.base)).obj l)) := by
  have hComp : ∀ {F1 F2 : CoherentEquivariantMaps G A ((torsorTotalSpace G).obj x.base)}
      (h : F1 = F2) {X : A.action.Grothendieck} (φ : X ⟶ F1.val.obj l),
      HEq (φ ≫ (Functor.Fiber.fiberInclusion.map (eqToHom h)).app l) φ := by
    rintro F1 _ rfl X φ
    rw [eqToHom_refl, Functor.Fiber.fiberInclusion.map_id, NatTrans.id_app]
    exact heq_of_eq (Category.comp_id φ)
  dsimp only [totalFiberApp]
  rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber,
    Functor.map_comp, Functor.map_comp, NatTrans.comp_app, NatTrans.comp_app]
  obtain ⟨h, hh⟩ := functorToIdCat_mapComp_inv_app
    ((torsorTotalSpace G).op ⋙ coherentEquivariantMapsFunctor G A) u.base v.base z.fiber
  rw [hh, ← Category.assoc]
  refine (hComp h _).trans ?_
  have hpre : (Functor.Fiber.fiberInclusion.map
        ((coherentEquivariantMapsPrecomp G A ((torsorTotalSpace G).map u.base)).map v.fiber)).app l =
      (Functor.Fiber.fiberInclusion.map v.fiber).app
        ((schemeActionLabelsMap G ((torsorTotalSpace G).map u.base)).obj l) :=
    precomp_map_fiber_app G ((torsorTotalSpace G).map u.base) v.fiber l
  exact heq_of_eq (congrArg ((Functor.Fiber.fiberInclusion.map u.fiber).app l ≫ ·) hpre)

/-- A commutative square in `StackActionQuotientTotal` induces equality of pushed-forward
labelled points and a heterogeneous square of `totalFiberApp` morphisms. -/
theorem totalFiberApp_square {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    {x y₁ y₂ z : StackActionQuotientTotal G A}
    {u₁ : x ⟶ y₁} {v₁ : y₁ ⟶ z} {u₂ : x ⟶ y₂} {v₂ : y₂ ⟶ z}
    (h : u₁ ≫ v₁ = u₂ ≫ v₂)
    (l : SchemeActionLabels G ((torsorTotalSpace G).obj x.base)) :
    (schemeActionLabelsMap G ((torsorTotalSpace G).map v₂.base)).obj
      ((schemeActionLabelsMap G ((torsorTotalSpace G).map u₂.base)).obj l) =
    (schemeActionLabelsMap G ((torsorTotalSpace G).map v₁.base)).obj
      ((schemeActionLabelsMap G ((torsorTotalSpace G).map u₁.base)).obj l) ∧
    HEq
      (totalFiberApp G u₁ l ≫
        totalFiberApp G v₁ ((schemeActionLabelsMap G ((torsorTotalSpace G).map u₁.base)).obj l))
      (totalFiberApp G u₂ l ≫
        totalFiberApp G v₂ ((schemeActionLabelsMap G ((torsorTotalSpace G).map u₂.base)).obj l)) := by
  have hbase : u₁.base ≫ v₁.base = u₂.base ≫ v₂.base :=
    congrArg Pseudofunctor.CoGrothendieck.Hom.base h
  refine ⟨?_, ?_⟩
  · rw [← schemeActionLabelsMap_comp_obj, ← schemeActionLabelsMap_comp_obj,
      ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, hbase]
  · have hcomp_heq : HEq (totalFiberApp G (u₁ ≫ v₁) l) (totalFiberApp G (u₂ ≫ v₂) l) := by
      have aux : ∀ {w₁ w₂ : x ⟶ z}, w₁ = w₂ →
          HEq (totalFiberApp G w₁ l) (totalFiberApp G w₂ l) := by
        rintro w₁ _ rfl
        exact HEq.rfl
      exact aux h
    exact (totalFiberApp_comp G u₁ v₁ l).symm.trans
      (hcomp_heq.trans (totalFiberApp_comp G u₂ v₂ l))

/-- Postcomposing a base morphism by an equality transport preserves heterogeneous equality. -/
theorem heq_comp_eqToHom {C : Type u₁} [Category.{v₁} C]
    {X Y₁ Y₂ Z : C} {f : X ⟶ Y₁} {g : X ⟶ Z} (h : Y₁ = Y₂) (hfg : HEq f g) :
    HEq (f ≫ eqToHom h) g := by
  subst h
  simpa only [eqToHom_refl, Category.comp_id] using hfg

/-- Transporting a binary compatibility identity along an invertible naturality square. -/
theorem precomp_fiber_step {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) {z : D} {uA uA' uB uB' : C}
    (χ : z ⟶ F.obj uB) (χ' : z ⟶ F.obj uB')
    (aA : uA ⟶ uA') (aB : uB ⟶ uB')
    (g : uA ⟶ uB) (g' : uA' ⟶ uB') [IsIso g] [IsIso g']
    (hnat : aA ≫ g' = g ≫ aB)
    (ha : χ ≫ F.map aB = χ') :
    (χ ≫ F.map (inv g)) ≫ F.map aA = χ' ≫ F.map (inv g') := by
  have hcomm : inv g ≫ aA = aB ≫ inv g' := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, ← hnat, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]
  have hF : F.map (inv g) ≫ F.map aA = F.map aB ≫ F.map (inv g') := by
    rw [← F.map_comp, hcomm, F.map_comp]
  calc
    (χ ≫ F.map (inv g)) ≫ F.map aA
        = χ ≫ F.map (inv g) ≫ F.map aA := by rw [Category.assoc]
    _ = χ ≫ F.map aB ≫ F.map (inv g') := by rw [hF]
    _ = (χ ≫ F.map aB) ≫ F.map (inv g') := by rw [Category.assoc]
    _ = χ' ≫ F.map (inv g') := by rw [ha]

/-- Transporting a ternary compatibility identity along an invertible naturality square up to
endpoint equality. -/
theorem precomp_morph_step {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) {z z' : D} {uA uA' uB uB' uB'' : C}
    (rA rB : z' ⟶ z) (hr : rA = rB)
    (χ : z ⟶ F.obj uB) (χB' : z' ⟶ F.obj uB') (χ' : z' ⟶ F.obj uB'')
    (vA : uA ⟶ uA') (vB : uB ⟶ uB')
    (g : uA ⟶ uB) (g' : uA' ⟶ uB'') [IsIso g] [IsIso g']
    (hU : uB' = uB'') (hχ' : HEq χB' χ')
    (hsq : HEq (vA ≫ g') (g ≫ vB))
    (hm : rB ≫ χ ≫ F.map vB = χB') :
    rA ≫ (χ ≫ F.map (inv g)) ≫ F.map vA = χ' ≫ F.map (inv g') := by
  subst hU
  cases eq_of_heq hχ'
  subst hr
  have hsq' : vA ≫ g' = g ≫ vB := eq_of_heq hsq
  have hcomm : inv g ≫ vA = vB ≫ inv g' := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, ← hsq', Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]
  have hF : F.map (inv g) ≫ F.map vA = F.map vB ≫ F.map (inv g') := by
    rw [← F.map_comp, hcomm, F.map_comp]
  calc
    rA ≫ (χ ≫ F.map (inv g)) ≫ F.map vA
        = rA ≫ χ ≫ F.map (inv g) ≫ F.map vA := by rw [Category.assoc χ]
    _ = rA ≫ χ ≫ F.map vB ≫ F.map (inv g') := by rw [hF]
    _ = (rA ≫ χ ≫ F.map vB) ≫ F.map (inv g') := by rw [Category.assoc rA, Category.assoc χ]
    _ = χB' ≫ F.map (inv g') := by rw [hm]

end Stack

end HodgeAtoms

end
