module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

public section

namespace HodgeAtoms

/-- The unit law descends along a monomorphism intertwining the transports. -/
private theorem pullbackTransport_unit_of_mono
    {X Y : Scheme}
    (a q : Y ⟶ X)
    (B E : X.Modules) (i : B ⟶ E)
    (t : (Scheme.Modules.pullback a).obj B ⟶ (Scheme.Modules.pullback q).obj B)
    (T : (Scheme.Modules.pullback a).obj E ⟶ (Scheme.Modules.pullback q).obj E)
    (sq : CommSq ((Scheme.Modules.pullback a).map i) t T ((Scheme.Modules.pullback q).map i))
    [Mono i] (u : X ⟶ Y) (hua : u ≫ a = 𝟙 X) (huq : u ≫ q = 𝟙 X)
    (h : (Scheme.Modules.pullbackId X).inv.app E ≫
        (Scheme.Modules.pullbackCongr hua.symm).hom.app E ≫
        (Scheme.Modules.pullbackComp u a).inv.app E ≫
        (Scheme.Modules.pullback u).map T ≫
        (Scheme.Modules.pullbackComp u q).hom.app E ≫
        (Scheme.Modules.pullbackCongr huq).hom.app E ≫
        (Scheme.Modules.pullbackId X).hom.app E =
      𝟙 E) :
      (Scheme.Modules.pullbackId X).inv.app B ≫
        (Scheme.Modules.pullbackCongr hua.symm).hom.app B ≫
        (Scheme.Modules.pullbackComp u a).inv.app B ≫
        (Scheme.Modules.pullback u).map t ≫
        (Scheme.Modules.pullbackComp u q).hom.app B ≫
        (Scheme.Modules.pullbackCongr huq).hom.app B ≫
        (Scheme.Modules.pullbackId X).hom.app B =
      𝟙 B := by
  have s₁ := CommSq.mk ((Scheme.Modules.pullbackId X).inv.naturality i)
  have s₂ := CommSq.mk ((Scheme.Modules.pullbackCongr hua.symm).hom.naturality i)
  have s₃ := CommSq.mk ((Scheme.Modules.pullbackComp u a).inv.naturality i)
  have s₄ := (Scheme.Modules.pullback u).map_commSq sq
  have s₅ := CommSq.mk ((Scheme.Modules.pullbackComp u q).hom.naturality i)
  have s₆ := CommSq.mk ((Scheme.Modules.pullbackCongr huq).hom.naturality i)
  have s₇ := CommSq.mk ((Scheme.Modules.pullbackId X).hom.naturality i)
  have w := (s₁.vert_comp (s₂.vert_comp (s₃.vert_comp (s₄.vert_comp
    (s₅.vert_comp (s₆.vert_comp s₇)))))).w
  apply (cancel_mono i).mp
  exact w.symm.trans ((congrArg (fun f => i ≫ f) h).trans
    ((Category.comp_id i).trans (Category.id_comp i).symm))

/-- The cocycle law descends along a split monomorphism intertwining the transports. -/
private theorem pullbackTransport_cocycle_of_splitMono
    {S X : Scheme} (G : Over S) (p : X ⟶ S)
    (a : (Over.forget S).obj (MonoidalLeftActionStruct.actionObj G (Over.mk p)) ⟶
      (Over.forget S).obj (Over.mk p))
    (q : (Over.forget S).obj (G ⊗ Over.mk p) ⟶ (Over.forget S).obj (Over.mk p))
    (B E : X.Modules) (i : B ⟶ E)
    (t : (Scheme.Modules.pullback a).obj B ⟶ (Scheme.Modules.pullback q).obj B)
    (T : (Scheme.Modules.pullback a).obj E ⟶ (Scheme.Modules.pullback q).obj E)
    (sq : CommSq ((Scheme.Modules.pullback a).map i) t T ((Scheme.Modules.pullback q).map i))
    (m bb r : (Over.forget S).obj ((G ⊗ G) ⊗ Over.mk p) ⟶
      (Over.forget S).obj (G ⊗ Over.mk p))
    (hma : m ≫ a = bb ≫ a) (hbq : bb ≫ q = r ≫ a)
    (hmq : m ≫ q = r ≫ q) (hi : SplitMono i)
    (h : (Scheme.Modules.pullbackComp m a).inv.app E ≫
         (Scheme.Modules.pullback m).map T ≫
         (Scheme.Modules.pullbackComp m q).hom.app E ≫
         (Scheme.Modules.pullbackCongr hmq).hom.app E =
       (Scheme.Modules.pullbackCongr hma).hom.app E ≫
         (Scheme.Modules.pullbackComp bb a).inv.app E ≫
         (Scheme.Modules.pullback bb).map T ≫
         (Scheme.Modules.pullbackComp bb q).hom.app E ≫
         (Scheme.Modules.pullbackCongr hbq).hom.app E ≫
         (Scheme.Modules.pullbackComp r a).inv.app E ≫
         (Scheme.Modules.pullback r).map T ≫
         (Scheme.Modules.pullbackComp r q).hom.app E) :
       (Scheme.Modules.pullbackComp m a).inv.app B ≫
         (Scheme.Modules.pullback m).map t ≫
         (Scheme.Modules.pullbackComp m q).hom.app B ≫
         (Scheme.Modules.pullbackCongr hmq).hom.app B =
       (Scheme.Modules.pullbackCongr hma).hom.app B ≫
         (Scheme.Modules.pullbackComp bb a).inv.app B ≫
         (Scheme.Modules.pullback bb).map t ≫
         (Scheme.Modules.pullbackComp bb q).hom.app B ≫
         (Scheme.Modules.pullbackCongr hbq).hom.app B ≫
         (Scheme.Modules.pullbackComp r a).inv.app B ≫
         (Scheme.Modules.pullback r).map t ≫
         (Scheme.Modules.pullbackComp r q).hom.app B := by
  have s₁ := CommSq.mk ((Scheme.Modules.pullbackComp m a).inv.naturality i)
  have s₂ := (Scheme.Modules.pullback m).map_commSq sq
  have s₃ := CommSq.mk ((Scheme.Modules.pullbackComp m q).hom.naturality i)
  have s₄ := CommSq.mk ((Scheme.Modules.pullbackCongr hmq).hom.naturality i)
  have left := (s₁.vert_comp (s₂.vert_comp (s₃.vert_comp s₄))).w
  have t₁ := CommSq.mk ((Scheme.Modules.pullbackCongr hma).hom.naturality i)
  have t₂ := CommSq.mk ((Scheme.Modules.pullbackComp bb a).inv.naturality i)
  have t₃ := (Scheme.Modules.pullback bb).map_commSq sq
  have t₄ := CommSq.mk ((Scheme.Modules.pullbackComp bb q).hom.naturality i)
  have t₅ := CommSq.mk ((Scheme.Modules.pullbackCongr hbq).hom.naturality i)
  have t₆ := CommSq.mk ((Scheme.Modules.pullbackComp r a).inv.naturality i)
  have t₇ := (Scheme.Modules.pullback r).map_commSq sq
  have t₈ := CommSq.mk ((Scheme.Modules.pullbackComp r q).hom.naturality i)
  have right := (t₁.vert_comp (t₂.vert_comp (t₃.vert_comp (t₄.vert_comp
    (t₅.vert_comp (t₆.vert_comp (t₇.vert_comp t₈))))))).w
  have := (hi.map (Scheme.Modules.pullback (r ≫ q))).mono
  apply (cancel_mono ((Scheme.Modules.pullback (r ≫ q)).map i)).mp
  exact left.symm.trans ((congrArg (fun f => (Scheme.Modules.pullback (m ≫ a)).map i ≫ f)
    h).trans right)

/-- Restrict a linearization's two laws along an intertwining split monomorphism. -/
@[blueprint "linearization_restrict_laws"]
theorem linearization_hom_laws_of_splitMono
    {S : Scheme} {G : Over S} [GrpObj G] {X : Scheme}
    (p : X ⟶ S) [ModObj G (Over.mk p)]
    (B E : X.Modules) (i : B ⟶ E) (hi : SplitMono i)
    (L : CoherentLinearizationGeneral (G := G) p E)
    (a : (Over.forget S).obj (MonoidalLeftActionStruct.actionObj G (Over.mk p)) ⟶
      (Over.forget S).obj (Over.mk p))
    (q : (Over.forget S).obj (G ⊗ Over.mk p) ⟶ (Over.forget S).obj (Over.mk p))
    (ha : a = (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p)))
    (hq : q = (Over.forget S).map (snd G (Over.mk p)))
    (t : (Scheme.Modules.pullback a).obj B ⟶
      (Scheme.Modules.pullback q).obj B)
    (hA : ((Scheme.Modules.pullback a).map i ≫
          (Scheme.Modules.pullbackCongr ha).hom.app E) ≫ L.pullbackIso.hom =
        (t ≫ (Scheme.Modules.pullback q).map i) ≫
          (Scheme.Modules.pullbackCongr hq).hom.app E) :
    (∀ (u : (Over.forget S).obj (Over.mk p) ⟶ (Over.forget S).obj (G ⊗ Over.mk p)),
      u = (Over.forget S).map ((λ_ (Over.mk p)).inv ≫ (η[G] ▷ (Over.mk p))) →
      ∀ (hua : u ≫ a = 𝟙 X) (huq : u ≫ q = 𝟙 X),
        (Scheme.Modules.pullbackId X).inv.app B ≫
        (Scheme.Modules.pullbackCongr hua.symm).hom.app B ≫
        (Scheme.Modules.pullbackComp u a).inv.app B ≫
        (Scheme.Modules.pullback u).map t ≫
        (Scheme.Modules.pullbackComp u q).hom.app B ≫
        (Scheme.Modules.pullbackCongr huq).hom.app B ≫
        (Scheme.Modules.pullbackId X).hom.app B =
      𝟙 B) ∧
    (∀ (m bb r : (Over.forget S).obj ((G ⊗ G) ⊗ Over.mk p) ⟶
        (Over.forget S).obj (G ⊗ Over.mk p)),
     m = (Over.forget S).map (μ[G] ▷ (Over.mk p)) →
     bb = (Over.forget S).map
       ((α_ G G (Over.mk p)).hom ≫ (G ◁ ModObj.smul (M := G) (X := Over.mk p))) →
     r = (Over.forget S).map ((α_ G G (Over.mk p)).hom ≫
       snd G (G ⊗ (Over.mk p))) →
     ∀ (hma : m ≫ a = bb ≫ a) (hbq : bb ≫ q = r ≫ a) (hmq : m ≫ q = r ≫ q),
       (Scheme.Modules.pullbackComp m a).inv.app B ≫
         (Scheme.Modules.pullback m).map t ≫
         (Scheme.Modules.pullbackComp m q).hom.app B ≫
         (Scheme.Modules.pullbackCongr hmq).hom.app B =
       (Scheme.Modules.pullbackCongr hma).hom.app B ≫
         (Scheme.Modules.pullbackComp bb a).inv.app B ≫
         (Scheme.Modules.pullback bb).map t ≫
         (Scheme.Modules.pullbackComp bb q).hom.app B ≫
         (Scheme.Modules.pullbackCongr hbq).hom.app B ≫
         (Scheme.Modules.pullbackComp r a).inv.app B ≫
         (Scheme.Modules.pullback r).map t ≫
         (Scheme.Modules.pullbackComp r q).hom.app B) := by
  have hE := L.cocycle
  extract_lets A Q M BB R hMA hBQ hMQ at hE
  change a = A at ha
  change q = Q at hq
  subst a q
  have h : ((Scheme.Modules.pullback A).map i ≫ 𝟙 _) ≫ L.pullbackIso.hom =
      (t ≫ (Scheme.Modules.pullback Q).map i) ≫ 𝟙 _ := hA
  rw [Category.comp_id, Category.comp_id] at h
  have sq := CommSq.mk h
  have hcoc := pullbackTransport_cocycle_of_splitMono G p A Q B E i t L.pullbackIso.hom sq
    M BB R hMA hBQ hMQ hi hE
  have hU := L.unit
  extract_lets (merge := true) (useContext := true) at hU
  rename_i U hUA hUQ
  have hunit := @pullbackTransport_unit_of_mono X ((Over.forget S).obj (G ⊗ Over.mk p))
    A Q B E i t L.pullbackIso.hom sq hi.mono U hUA hUQ hU
  -- Check each law at the very witnesses extracted from L.
  have atProof {P : Prop} (x : P) {F : P → Prop} (hx : F x) : ∀ y, F y := fun _ => hx
  constructor
  · intro u hu
    change u = U at hu
    subst u
    refine atProof hUA ?_
    refine atProof hUQ ?_
    exact hunit
  · intro m bb r hm hbb hr
    change m = M at hm
    change bb = BB at hbb
    change r = R at hr
    subst m bb r
    refine atProof hMA ?_
    refine atProof hBQ ?_
    refine atProof hMQ ?_
    exact hcoc

end HodgeAtoms
