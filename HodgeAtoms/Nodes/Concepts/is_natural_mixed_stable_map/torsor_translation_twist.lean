module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.groupoid
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.torsorTotalSpace
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_map.api
import HodgeAtoms.Nodes.«def».stack_layer.equivariant_unit_functor
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullMap_fac
import Mathlib.AlgebraicGeometry.Sites.Fpqc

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

/-- Translation by a `V`-point `t : V ⟶ G.X` on a commutative `G`-torsor `x` over `V` is an
automorphism of `x` in the quotient stack `[Spec/G](V)`. -/
def torsorTranslationIso {S : Scheme.{u}} (G : Grp (Over S)) [IsCommMonObj G.X]
    {V : Over S} (x : QuotientStackObj G.X (Over.mk (𝟙 S)) V) (t : V ⟶ G.X) : x ≅ x := by
  letI : ModObj G.X x.E := x.act
  letI : IsFppfGTorsor (G := G.X) x.π := x.isTorsor
  have hf_π : ∀ s : V ⟶ G.X, ((x.π ≫ s) • (𝟙 x.E)) ≫ x.π = x.π := fun s => by
    rw [Hom.smul_def, Category.assoc, x.isTorsor.actOver, lift_snd_assoc, Category.id_comp]
  have hf_comp : ∀ s₁ s₂ : V ⟶ G.X,
      ((x.π ≫ s₁) • (𝟙 x.E)) ≫ ((x.π ≫ s₂) • (𝟙 x.E)) = (x.π ≫ (s₂ * s₁)) • (𝟙 x.E) :=
    fun s₁ s₂ => by
      rw [ModObj.comp_smul, ← Category.assoc, hf_π s₁, Category.comp_id, ← mul_smul,
        ← MonObj.comp_mul]
  let mkHom : ∀ s : V ⟶ G.X, QuotientStackHom x x := fun s =>
    let f : x.E ⟶ x.E := (x.π ≫ s) • (𝟙 x.E)
    have hf_inv1 : f ≫ ((x.π ≫ s⁻¹) • (𝟙 x.E)) = 𝟙 x.E := by
      dsimp only [f]
      rw [hf_comp, inv_mul_cancel, MonObj.comp_one, one_smul]
    have hf_inv2 : ((x.π ≫ s⁻¹) • (𝟙 x.E)) ≫ f = 𝟙 x.E := by
      dsimp only [f]
      rw [hf_comp, mul_inv_cancel, MonObj.comp_one, one_smul]
    have hf_iso : IsIso f := ⟨⟨(x.π ≫ s⁻¹) • (𝟙 x.E), hf_inv1, hf_inv2⟩⟩
    have hf_mod : IsModHom G.X f := by
      refine ⟨?_⟩
      change γ[G.X, x.E] ≫ ((x.π ≫ s) • (𝟙 x.E)) = (G.X ◁ ((x.π ≫ s) • (𝟙 x.E))) ≫ γ[G.X, x.E]
      have hγ_eq : (γ[G.X, x.E] : G.X ⊗ x.E ⟶ x.E) =
          (fst G.X x.E : G.X ⊗ x.E ⟶ G.X) • (snd G.X x.E : G.X ⊗ x.E ⟶ x.E) := by
        rw [Hom.smul_def, lift_fst_snd, Category.id_comp]
      have h1 : γ[G.X, x.E] ≫ ((x.π ≫ s) • (𝟙 x.E)) =
          ((snd G.X x.E ≫ (x.π ≫ s)) * fst G.X x.E) • snd G.X x.E := by
        rw [ModObj.comp_smul, Category.comp_id, ← Category.assoc, x.isTorsor.actOver,
          Category.assoc, hγ_eq, ← mul_smul]
      have h2 : (G.X ◁ ((x.π ≫ s) • (𝟙 x.E))) ≫ γ[G.X, x.E] =
          (fst G.X x.E * (snd G.X x.E ≫ (x.π ≫ s))) • snd G.X x.E := by
        have hlift : (G.X ◁ ((x.π ≫ s) • (𝟙 x.E))) =
            lift (fst G.X x.E) (snd G.X x.E ≫ ((x.π ≫ s) • (𝟙 x.E))) := by
          ext1 <;> simp
        rw [hlift, ← Hom.smul_def, ModObj.comp_smul, Category.comp_id, ← mul_smul]
      rw [h1, h2, mul_comm]
    { u := f
      overT := hf_π s
      isIso := hf_iso
      equivariant := hf_mod
      commutes := Over.mkIdTerminal.hom_ext _ _ }
  exact
    { hom := mkHom t
      inv := mkHom t⁻¹
      hom_inv_id := QuotientStackHom.ext (by
        change ((x.π ≫ t) • (𝟙 x.E)) ≫ ((x.π ≫ t⁻¹) • (𝟙 x.E)) = 𝟙 x.E
        rw [hf_comp, inv_mul_cancel, MonObj.comp_one, one_smul])
      inv_hom_id := QuotientStackHom.ext (by
        change ((x.π ≫ t⁻¹) • (𝟙 x.E)) ≫ ((x.π ≫ t) • (𝟙 x.E)) = 𝟙 x.E
        rw [hf_comp, mul_inv_cancel, MonObj.comp_one, one_smul]) }

/-- The underlying total-space morphism of `torsorTranslationIso G x t` is translation by `t`. -/
theorem torsorTranslationIso_hom_u {S : Scheme.{u}} (G : Grp (Over S)) [IsCommMonObj G.X]
    {V : Over S} (x : QuotientStackObj G.X (Over.mk (𝟙 S)) V) (t : V ⟶ G.X) :
    letI : ModObj G.X x.E := x.act
    (torsorTranslationIso G x t).hom.u = (x.π ≫ t) • (𝟙 x.E) := by
  rfl

/-- Two morphisms in the total category of the torsor stack with the same base morphism and the
same induced map on total spaces are equal. -/
theorem torsorTotalSpace_map_injective {S : Scheme.{u}} (G : Grp (Over S))
    {x y : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck}
    {φ ψ : x ⟶ y} (hb : φ.base = ψ.base)
    (ht : ((torsorTotalSpace G).map φ).hom = ((torsorTotalSpace G).map ψ).hom) :
    φ = ψ := by
  rcases φ with ⟨b₁, f₁⟩
  rcases ψ with ⟨b₂, f₂⟩
  dsimp only at hb ht
  subst hb
  congr 1
  apply QuotientStackHom.ext
  apply pullback.hom_ext
  · exact ht
  · exact f₁.overT.trans f₂.overT.symm

/-- The total-space functor sends a vertical fibre morphism `ι.map f` to `f.u`. -/
theorem torsorTotalSpace_map_iota {S : Scheme.{u}} (G : Grp (Over S))
    {V : Over S} {x y : QuotientStackObj G.X (Over.mk (𝟙 S)) V} (f : x ⟶ y) :
    ((torsorTotalSpace G).map
      ((Pseudofunctor.CoGrothendieck.ι (quotientSlice G.X (Over.mk (𝟙 S))) V).map f)).hom =
      f.u := by
  change (f.u ≫ ((QuotientStack.pullbackIdIso (G := G.X) (P := Over.mk (𝟙 S)) V).inv.app y).u) ≫
    pullback.fst y.π (𝟙 V) = f.u
  rw [Category.assoc]
  have hid : ((QuotientStack.pullbackIdIso (G := G.X) (P := Over.mk (𝟙 S)) V).inv.app y).u ≫
      pullback.fst y.π (𝟙 V) = 𝟙 y.E :=
    congrArg QuotientStackHom.u
      ((QuotientStack.pullbackIdIso (G := G.X) (P := Over.mk (𝟙 S)) V).inv_hom_id_app y)
  rw [hid, Category.comp_id]

/-- Any two morphisms of `G`-torsors over the same base morphism differ by translation by a unique
section of `G` over the source base. -/
theorem torsorMap_existsUnique_ratio {S : Scheme.{u}} (G : Grp (Over S)) [IsCommMonObj G.X]
    {x y : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck}
    (f g : x ⟶ y) (hbase : f.base = g.base) :
    letI : ModObj G.X y.fiber.E := y.fiber.act
    ∃! t : x.base ⟶ G.X,
      (x.fiber.π ≫ t) • (show x.fiber.E ⟶ y.fiber.E from ((torsorTotalSpace G).map f).hom) =
        ((torsorTotalSpace G).map g).hom := by
  let : ModObj G.X x.fiber.E := x.fiber.act
  let : ModObj G.X y.fiber.E := y.fiber.act
  let : IsFppfGTorsor (G := G.X) x.fiber.π := x.fiber.isTorsor
  let : IsFppfGTorsor (G := G.X) y.fiber.π := y.fiber.isTorsor
  let Ef : x.fiber.E ⟶ y.fiber.E := ((torsorTotalSpace G).map f).hom
  let Eg : x.fiber.E ⟶ y.fiber.E := ((torsorTotalSpace G).map g).hom
  have : IsModHom G.X Ef := ((torsorTotalSpace G).map f).isModHom
  have : IsModHom G.X Eg := ((torsorTotalSpace G).map g).isModHom
  have hproj : Ef ≫ y.fiber.π = Eg ≫ y.fiber.π := by
    rw [torsorTotalSpace_map_π f, torsorTotalSpace_map_π g, hbase]
  obtain ⟨k, hk, hk_uniq⟩ := IsFppfGTorsor.existsUnique_smul_eq (G := G.X) y.fiber.π Ef Eg hproj
  have : Flat x.fiber.π.left := x.fiber.isTorsor.isFlat
  have : Surjective x.fiber.π.left := x.fiber.isTorsor.isSurjective
  have : LocallyOfFinitePresentation x.fiber.π.left := x.fiber.isTorsor.locallyOfFinitePresentation
  have : Epi x.fiber.π.left := Flat.epi_of_flat_of_surjective _
  have hs : Presieve.IsSheafFor (yoneda.obj G.X.left) (Presieve.singleton x.fiber.π.left) :=
    (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (J := Scheme.fppfTopology)
      (yoneda.obj G.X.left)).isSheafFor_of_mem_precoverage
      (Scheme.Hom.singleton_mem_fppfPrecoverage _)
  obtain ⟨tL, htL, _⟩ := (Presieve.isSheafFor_singleton.mp hs) k.left (by
    intro W a b hab
    let W₀ : Over S := Over.mk (a ≫ x.fiber.E.hom)
    let a' : W₀ ⟶ x.fiber.E := Over.homMk a rfl
    let b' : W₀ ⟶ x.fiber.E := Over.homMk b (by
      change b ≫ x.fiber.E.hom = a ≫ x.fiber.E.hom
      rw [← Over.w x.fiber.π, ← Category.assoc, ← Category.assoc, hab])
    have hab' : a' ≫ x.fiber.π = b' ≫ x.fiber.π := Over.OverMorphism.ext hab
    obtain ⟨l, hl, _⟩ := IsFppfGTorsor.existsUnique_smul_eq (G := G.X) x.fiber.π a' b' hab'
    have hsm : (b' ≫ k) • (b' ≫ Ef) = (a' ≫ k) • (b' ≫ Ef) := by
      calc (b' ≫ k) • (b' ≫ Ef)
          = b' ≫ (k • Ef) := (ModObj.comp_smul b' k Ef).symm
        _ = b' ≫ Eg := by rw [hk]
        _ = (l • a') ≫ Eg := by rw [hl]
        _ = l • (a' ≫ Eg) := IsModHom.map_smul Eg l a'
        _ = l • (a' ≫ (k • Ef)) := by rw [hk]
        _ = l • ((a' ≫ k) • (a' ≫ Ef)) := by rw [ModObj.comp_smul]
        _ = (l * (a' ≫ k)) • (a' ≫ Ef) := (mul_smul _ _ _).symm
        _ = ((a' ≫ k) * l) • (a' ≫ Ef) := by rw [mul_comm]
        _ = (a' ≫ k) • (l • (a' ≫ Ef)) := mul_smul _ _ _
        _ = (a' ≫ k) • ((l • a') ≫ Ef) := by rw [← IsModHom.map_smul Ef l a']
        _ = (a' ≫ k) • (b' ≫ Ef) := by rw [hl]
    have hsame : (b' ≫ Ef) ≫ y.fiber.π = (b' ≫ Eg) ≫ y.fiber.π := by
      rw [Category.assoc, Category.assoc, hproj]
    have heq : b' ≫ k = a' ≫ k := by
      have h1 : (b' ≫ k) • (b' ≫ Ef) = b' ≫ Eg := by
        rw [← ModObj.comp_smul, hk]
      have h2 : (a' ≫ k) • (b' ≫ Ef) = b' ≫ Eg := hsm.symm.trans h1
      obtain ⟨_, _, hu⟩ := IsFppfGTorsor.existsUnique_smul_eq (G := G.X) y.fiber.π
        (b' ≫ Ef) (b' ≫ Eg) hsame
      exact (hu _ h1).trans (hu _ h2).symm
    exact (congrArg CommaMorphism.left heq).symm)
  change x.fiber.π.left ≫ tL = k.left at htL
  have htW : tL ≫ G.X.hom = x.base.hom := by
    apply (cancel_epi x.fiber.π.left).mp
    rw [← Category.assoc, htL, Over.w k, Over.w x.fiber.π]
  let t : x.base ⟶ G.X := Over.homMk tL htW
  have hπt : x.fiber.π ≫ t = k := Over.OverMorphism.ext htL
  refine ⟨t, ?_, fun t' ht' => ?_⟩
  · change (x.fiber.π ≫ t) • Ef = Eg
    rw [hπt, hk]
  · have h1 : x.fiber.π ≫ t' = k := hk_uniq (x.fiber.π ≫ t') ht'
    apply Over.OverMorphism.ext
    apply (cancel_epi x.fiber.π.left).mp
    exact (congrArg CommaMorphism.left h1).trans htL.symm

/-- Build an automorphism of a strong transformation into `sliceExtension H` from fibrewise
object automorphisms that commute with fibre morphisms and pullbacks. -/
def sliceExtension_selfIso_mk {S : Scheme.{u}}
    {H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {K : SchPseudofunctor.{u}}
    (F : K ⟶ sliceExtension H)
    (comp : ∀ (V : Scheme.{u}) (x : K.obj ⟨op V⟩),
      (F.app ⟨op V⟩).toFunctor.obj x ≅ (F.app ⟨op V⟩).toFunctor.obj x)
    (hnat : ∀ (V : Scheme.{u}) {x y : K.obj ⟨op V⟩} (f : x ⟶ y),
      (comp V x).hom.1 ≫ ((F.app ⟨op V⟩).toFunctor.map f).1 =
        ((F.app ⟨op V⟩).toFunctor.map f).1 ≫ (comp V y).hom.1)
    (hpull : ∀ {V' V : Scheme.{u}} (f : V' ⟶ V) (x : K.obj ⟨op V⟩),
      (comp V' ((K.map f.op.toLoc).toFunctor.obj x)).hom.1 ≫
          ((F.naturality f.op.toLoc).hom.toNatTrans.app x).1 =
        ((F.naturality f.op.toLoc).hom.toNatTrans.app x).1 ≫
          ((SliceExtension.pull f).map (comp V x).hom).1) :
    F ≅ F :=
  Pseudofunctor.StrongTrans.isoMk
    (fun V => Cat.Hom.isoMk (NatIso.ofComponents
      (fun x => comp V.as.unop x)
      (fun f => Functor.Fiber.hom_ext (hnat V.as.unop f).symm)))
    (fun {V W} f => by
      apply Cat.Hom₂.ext
      ext x
      exact Functor.Fiber.hom_ext (hpull f.as.unop x))

/-- Torsor translations commute with arbitrary morphisms in the total category of `quotientSlice`
when the translating sections are compatible along the base morphism. -/
theorem torsorTranslationIso_total_nat {S : Scheme.{u}} (G : Grp (Over S)) [IsCommMonObj G.X]
    {a b : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck}
    (m : a ⟶ b) (t_a : a.base ⟶ G.X) (t_b : b.base ⟶ G.X) (ht : m.base ≫ t_b = t_a) :
    (Pseudofunctor.CoGrothendieck.ι (quotientSlice G.X (Over.mk (𝟙 S))) a.base).map
        (torsorTranslationIso G a.fiber t_a).hom ≫ m =
      m ≫ (Pseudofunctor.CoGrothendieck.ι (quotientSlice G.X (Over.mk (𝟙 S))) b.base).map
        (torsorTranslationIso G b.fiber t_b).hom := by
  let H := quotientSlice G.X (Over.mk (𝟙 S))
  apply torsorTotalSpace_map_injective G
  · change 𝟙 a.base ≫ m.base = m.base ≫ 𝟙 b.base
    rw [Category.id_comp, Category.comp_id]
  · let : ModObj G.X a.fiber.E := a.fiber.act
    let : ModObj G.X b.fiber.E := b.fiber.act
    let Em : a.fiber.E ⟶ b.fiber.E := ((torsorTotalSpace G).map m).hom
    have : IsModHom G.X Em := ((torsorTotalSpace G).map m).isModHom
    rw [Functor.map_comp, Functor.map_comp]
    change ((torsorTotalSpace G).map ((Pseudofunctor.CoGrothendieck.ι H a.base).map
        (torsorTranslationIso G a.fiber t_a).hom)).hom ≫ Em =
      Em ≫ ((torsorTotalSpace G).map ((Pseudofunctor.CoGrothendieck.ι H b.base).map
        (torsorTranslationIso G b.fiber t_b).hom)).hom
    rw [torsorTotalSpace_map_iota, torsorTotalSpace_map_iota,
      torsorTranslationIso_hom_u, torsorTranslationIso_hom_u]
    rw [IsModHom.map_smul Em, ModObj.comp_smul, Category.id_comp Em, Category.comp_id Em,
      ← Category.assoc, torsorTotalSpace_map_π m, Category.assoc, ht]

/-- Transporting `SliceExtension.g a` along `a.2` recovers `a.1.base.hom`. -/
theorem eqToHom_comp_sliceExtension_g {S V : Scheme.{u}}
    {H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} (a : (totalProj H).Fiber V) :
    eqToHom a.2 ≫ SliceExtension.g a = a.1.base.hom := by
  rcases a with ⟨A, rfl⟩
  exact Category.id_comp A.base.hom

/-- Lift a natural family of `G`-valued scheme morphisms on a stack `K` to an automorphism of any
morphism `F : K ⟶ sliceExtension (quotientSlice G.X (Over.mk (𝟙 S)))`. -/
def sliceQuotientTranslationIso {S : Scheme.{u}} (G : Grp (Over S)) [IsCommMonObj G.X]
    {K : SchPseudofunctor.{u}}
    (F : K ⟶ sliceExtension (quotientSlice G.X (Over.mk (𝟙 S))))
    (h : ∀ (V : Scheme.{u}), K.obj ⟨op V⟩ → (V ⟶ G.X.left))
    (h_hom : ∀ (V : Scheme.{u}) {x y : K.obj ⟨op V⟩}, (x ⟶ y) → h V x = h V y)
    (h_pull : ∀ {V' V : Scheme.{u}} (f : V' ⟶ V) (x : K.obj ⟨op V⟩),
      h V' ((K.map f.op.toLoc).toFunctor.obj x) = f ≫ h V x)
    (h_over : ∀ (V : Scheme.{u}) (x : K.obj ⟨op V⟩),
      h V x ≫ G.X.hom = SliceExtension.g ((F.app ⟨op V⟩).toFunctor.obj x)) :
    F ≅ F := by
  let H := quotientSlice G.X (Over.mk (𝟙 S))
  let u (V : Scheme.{u}) (x : K.obj ⟨op V⟩) :
      ((F.app ⟨op V⟩).toFunctor.obj x).1.base ⟶ G.X :=
    let a : (totalProj H).Fiber V := (F.app ⟨op V⟩).toFunctor.obj x
    Over.homMk (eqToHom a.2 ≫ h V x) (by
      change (eqToHom a.2 ≫ h V x) ≫ G.X.hom = a.1.base.hom
      rw [Category.assoc, h_over V x, eqToHom_comp_sliceExtension_g a])
  let comp (V : Scheme.{u}) (x : K.obj ⟨op V⟩) :
      ((F.app ⟨op V⟩).toFunctor.obj x) ≅ ((F.app ⟨op V⟩).toFunctor.obj x) :=
    let a : (totalProj H).Fiber V := (F.app ⟨op V⟩).toFunctor.obj x
    let e := torsorTranslationIso G a.1.fiber (u V x)
    let φ : a.1 ⟶ a.1 := (Pseudofunctor.CoGrothendieck.ι H a.1.base).map e.hom
    let ψ : a.1 ⟶ a.1 := (Pseudofunctor.CoGrothendieck.ι H a.1.base).map e.inv
    have hφ : (totalProj H).IsHomLift (𝟙 V) φ :=
      IsHomLift.of_fac' (p := totalProj H) (𝟙 V) φ a.2 a.2 (by
        change 𝟙 a.1.base.left = eqToHom a.2 ≫ 𝟙 V ≫ eqToHom a.2.symm
        rw [Category.id_comp, eqToHom_trans, eqToHom_refl]; rfl)
    have hψ : (totalProj H).IsHomLift (𝟙 V) ψ :=
      IsHomLift.of_fac' (p := totalProj H) (𝟙 V) ψ a.2 a.2 (by
        change 𝟙 a.1.base.left = eqToHom a.2 ≫ 𝟙 V ≫ eqToHom a.2.symm
        rw [Category.id_comp, eqToHom_trans, eqToHom_refl]; rfl)
    { hom := ⟨φ, hφ⟩
      inv := ⟨ψ, hψ⟩
      hom_inv_id := Functor.Fiber.hom_ext (by
        change φ ≫ ψ = 𝟙 a.1
        dsimp only [φ, ψ]
        rw [← Functor.map_comp, e.hom_inv_id]
        exact (Pseudofunctor.CoGrothendieck.ι H a.1.base).map_id a.1.fiber)
      inv_hom_id := Functor.Fiber.hom_ext (by
        change ψ ≫ φ = 𝟙 a.1
        dsimp only [φ, ψ]
        rw [← Functor.map_comp, e.inv_hom_id]
        exact (Pseudofunctor.CoGrothendieck.ι H a.1.base).map_id a.1.fiber) }
  have hnat_proof : ∀ (V : Scheme.{u}) {x y : K.obj ⟨op V⟩} (f : x ⟶ y),
      (comp V x).hom.1 ≫ ((F.app ⟨op V⟩).toFunctor.map f).1 =
        ((F.app ⟨op V⟩).toFunctor.map f).1 ≫ (comp V y).hom.1 := by
    intro V x y f
    let a : (totalProj H).Fiber V := (F.app ⟨op V⟩).toFunctor.obj x
    let b : (totalProj H).Fiber V := (F.app ⟨op V⟩).toFunctor.obj y
    let mf : a ⟶ b := (F.app ⟨op V⟩).toFunctor.map f
    refine torsorTranslationIso_total_nat G mf.1 (u V x) (u V y) ?_
    apply Over.OverMorphism.ext
    have := mf.2
    have hfac := IsHomLift.fac' (totalProj H) (𝟙 V) mf.1
    change mf.1.base.left ≫ eqToHom b.2 ≫ h V y = eqToHom a.2 ≫ h V x
    have hm : mf.1.base.left = eqToHom a.2 ≫ 𝟙 V ≫ eqToHom b.2.symm := hfac
    rw [hm]
    simp only [Category.id_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, h_hom V f]
  have hpull_proof : ∀ {V' V : Scheme.{u}} (f : V' ⟶ V) (x : K.obj ⟨op V⟩),
      (comp V' ((K.map f.op.toLoc).toFunctor.obj x)).hom.1 ≫
          ((F.naturality f.op.toLoc).hom.toNatTrans.app x).1 =
        ((F.naturality f.op.toLoc).hom.toNatTrans.app x).1 ≫
          ((SliceExtension.pull f).map (comp V x).hom).1 := by
    intro V' V f x
    let a : (totalProj H).Fiber V := (F.app ⟨op V⟩).toFunctor.obj x
    let b : (totalProj H).Fiber V' := (F.app ⟨op V'⟩).toFunctor.obj ((K.map f.op.toLoc).toFunctor.obj x)
    let pa : (totalProj H).Fiber V' := (SliceExtension.pull f).obj a
    let natx : b ⟶ pa := (F.naturality f.op.toLoc).hom.toNatTrans.app x
    let cLift : pa.1 ⟶ a.1 :=
      let g_a : Over.mk (f ≫ SliceExtension.g a) ⟶ Over.mk (SliceExtension.g a) :=
        Over.homMk f rfl
      let xa : H.obj ⟨op (Over.mk (SliceExtension.g a))⟩ := (SliceExtension.base_eq a).symm ▸ a.1.fiber
      let d := Pseudofunctor.CoGrothendieck.domainCartesianLift xa g_a
      Eq.mp (congrArg (fun z => d ⟶ Subtype.val z) (SliceExtension.mk_eta a))
        (Pseudofunctor.CoGrothendieck.cartesianLift xa g_a)
    have hfac : ((SliceExtension.pull f).map (comp V x).hom).1 ≫ cLift =
        cLift ≫ (comp V x).hom.1 := SliceExtension.pullMap_fac f (comp V x).hom
    have hsc : (totalProj H).IsStronglyCartesian f cLift :=
      SliceExtension.cart_isStronglyCartesian f a
    have hcLift_lift : (totalProj H).IsHomLift f cLift := hsc.toIsHomLift
    have hpull_u : (natx.1 ≫ cLift).base ≫ u V x =
        u V' ((K.map f.op.toLoc).toFunctor.obj x) := by
      have hcomp_lift : (totalProj H).IsHomLift f (natx.1 ≫ cLift) := by
        have := natx.2
        have := hcLift_lift
        exact IsHomLift.comp_lift_id_left (totalProj H) f cLift natx.1
      have hbf := IsHomLift.fac' (totalProj H) f (natx.1 ≫ cLift)
      apply Over.OverMorphism.ext
      change (natx.1 ≫ cLift).base.left ≫ eqToHom a.2 ≫ h V x =
        eqToHom b.2 ≫ h V' ((K.map f.op.toLoc).toFunctor.obj x)
      have hm : (natx.1 ≫ cLift).base.left = eqToHom b.2 ≫ f ≫ eqToHom a.2.symm := hbf
      rw [hm]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, h_pull f x]
    have hcomp_eq : ((comp V' ((K.map f.op.toLoc).toFunctor.obj x)).hom.1 ≫ natx.1) ≫ cLift =
        (natx.1 ≫ ((SliceExtension.pull f).map (comp V x).hom).1) ≫ cLift := by
      rw [Category.assoc, Category.assoc, hfac, ← Category.assoc natx.1 cLift]
      exact torsorTranslationIso_total_nat G (natx.1 ≫ cLift)
        (u V' ((K.map f.op.toLoc).toFunctor.obj x)) (u V x) hpull_u
    have hlift_lhs : (totalProj H).IsHomLift (𝟙 V')
        ((comp V' ((K.map f.op.toLoc).toFunctor.obj x)).hom.1 ≫ natx.1) := by
      have := (comp V' ((K.map f.op.toLoc).toFunctor.obj x)).hom.2
      have := natx.2
      exact IsHomLift.comp_lift_id_left (totalProj H) (𝟙 V') _ _
    have hlift_rhs : (totalProj H).IsHomLift (𝟙 V')
        (natx.1 ≫ ((SliceExtension.pull f).map (comp V x).hom).1) := by
      have := natx.2
      have := ((SliceExtension.pull f).map (comp V x).hom).2
      exact IsHomLift.comp_lift_id_left (totalProj H) (𝟙 V') _ _
    have hlift_comp : (totalProj H).IsHomLift f
        ((natx.1 ≫ ((SliceExtension.pull f).map (comp V x).hom).1) ≫ cLift) := by
      have := hlift_rhs
      have := hcLift_lift
      exact IsHomLift.comp_lift_id_left (totalProj H) f cLift _
    exact (@Functor.IsStronglyCartesian.universal_property _ _ _ _ (totalProj H)
      V' V pa.1 a.1 f cLift hsc V' b.1 (𝟙 V') f (Category.id_comp f).symm
      ((natx.1 ≫ ((SliceExtension.pull f).map (comp V x).hom).1) ≫ cLift) hlift_comp).unique
      ⟨hlift_lhs, hcomp_eq⟩ ⟨hlift_rhs, rfl⟩
  exact sliceExtension_selfIso_mk F comp hnat_proof hpull_proof

/-- The underlying morphism in the torsor total category of `sliceQuotientTranslationIso` at `x`
is `ι.map (torsorTranslationIso G _ _).hom`. -/
theorem sliceQuotientTranslationIso_app_hom {S : Scheme.{u}} (G : Grp (Over S)) [IsCommMonObj G.X]
    {K : SchPseudofunctor.{u}}
    (F : K ⟶ sliceExtension (quotientSlice G.X (Over.mk (𝟙 S))))
    (h : ∀ (V : Scheme.{u}), K.obj ⟨op V⟩ → (V ⟶ G.X.left))
    (h_hom : ∀ (V : Scheme.{u}) {x y : K.obj ⟨op V⟩}, (x ⟶ y) → h V x = h V y)
    (h_pull : ∀ {V' V : Scheme.{u}} (f : V' ⟶ V) (x : K.obj ⟨op V⟩),
      h V' ((K.map f.op.toLoc).toFunctor.obj x) = f ≫ h V x)
    (h_over : ∀ (V : Scheme.{u}) (x : K.obj ⟨op V⟩),
      h V x ≫ G.X.hom = SliceExtension.g ((F.app ⟨op V⟩).toFunctor.obj x))
    (V : Scheme.{u}) (x : K.obj ⟨op V⟩) :
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let a : (totalProj H).Fiber V := (F.app ⟨op V⟩).toFunctor.obj x
    let u : a.1.base ⟶ G.X := Over.homMk (eqToHom a.2 ≫ h V x) (by
      change (eqToHom a.2 ≫ h V x) ≫ G.X.hom = a.1.base.hom
      rw [Category.assoc, h_over V x, eqToHom_comp_sliceExtension_g a])
    (((sliceQuotientTranslationIso G F h h_hom h_pull h_over).hom.as.app ⟨op V⟩).toNatTrans.app x).1 =
      (Pseudofunctor.CoGrothendieck.ι H a.1.base).map (torsorTranslationIso G a.1.fiber u).hom := by
  dsimp only [sliceQuotientTranslationIso, sliceExtension_selfIso_mk]
  rfl

end HodgeAtoms.Stack
