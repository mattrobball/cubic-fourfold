module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.QuotientIso
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe w v₁ u₁ v₂ u₂

variable {X : Type u₁} [Category.{v₁} X] {J : GrothendieckTopology X}
  {Y : Type u₂} [Category.{v₂} Y] {K : GrothendieckTopology Y}

section GenericTorsorTransport

variable {D : Type*} [Category D] {D' : Type*} [Category D']
  {KD : GrothendieckTopology D} {KD' : GrothendieckTopology D'}

/-- The transport of a torsor along a continuous and cocontinuous functor `F` of sites, given an
identification `e` of the groups `G(W) ≃* G'(F W)` compatible with restriction: the sheaf is the
pushforward of the underlying sheaf along `F`, `g` acting as `e g`. -/
abbrev csaTransportTorsor (F : D ⥤ D') [F.IsContinuous KD KD'] [F.IsCocontinuous KD KD']
    {G : Sheaf KD GrpCat.{w}} {G' : Sheaf KD' GrpCat.{w}}
    (e : ∀ W : Dᵒᵖ, G.obj.obj W ≃* G'.obj.obj (op (F.obj W.unop)))
    (he : ∀ {W W' : Dᵒᵖ} (f : W ⟶ W') (g : G.obj.obj W),
      e W' (G.obj.map f g) = G'.obj.map (F.map f.unop).op (e W g))
    (P : Sheaf.Torsor G') : Sheaf.Torsor G where
  sheaf := (F.sheafPushforwardContinuous (Type w) KD KD').obj P.sheaf
  mulAction W := letI := P.mulAction (op (F.obj W.unop))
    MulAction.compHom (P.sheaf.obj.obj (op (F.obj W.unop))) (e W).toMonoidHom
  map_smul W W' f g p := by
    change P.sheaf.obj.map (F.map f.unop).op
        (@HSMul.hSMul _ (P.sheaf.obj.obj (op (F.obj W.unop))) _ instHSMul (e W g) p) =
      @HSMul.hSMul _ (P.sheaf.obj.obj (op (F.obj W'.unop))) _ instHSMul (e W' (G.obj.map f g))
        (P.sheaf.obj.map (F.map f.unop).op p)
    rw [he]
    exact P.map_smul _ _ _
  coversTop W := by
    refine KD.superset_covering ?_ (Functor.cover_lift F KD KD' (P.coversTop (F.obj W)))
    rintro Z f ⟨⟨Y, hY⟩, ⟨h⟩⟩
    exact ⟨⟨Z, ⟨P.sheaf.obj.map h.op hY.some⟩⟩, ⟨𝟙 Z⟩⟩
  bijective W := (P.bijective (op (F.obj W.unop))).comp
    ((e W).bijective.prodMap Function.bijective_id)

/-- For an arrow of abelian sheaves, the transported torsor's sections are those of the original
torsor. This is an abbreviation so that the underlying sheaf is definitionally the pushforward. -/
theorem csaTransportTorsor_sheaf_obj (F : D ⥤ D') [F.IsContinuous KD KD']
    [F.IsCocontinuous KD KD']
    {G : Sheaf KD GrpCat.{w}} {G' : Sheaf KD' GrpCat.{w}}
    (e : ∀ W : Dᵒᵖ, G.obj.obj W ≃* G'.obj.obj (op (F.obj W.unop)))
    (he : ∀ {W W' : Dᵒᵖ} (f : W ⟶ W') (g : G.obj.obj W),
      e W' (G.obj.map f g) = G'.obj.map (F.map f.unop).op (e W g))
    (P : Sheaf.Torsor G') (W : Dᵒᵖ) :
    (csaTransportTorsor F e he P).sheaf.obj.obj W =
      P.sheaf.obj.obj (op (F.obj W.unop)) :=
  rfl

/-- The action on a transported torsor is the action of the transported group element. -/
theorem csaTransportTorsor_smul (F : D ⥤ D') [F.IsContinuous KD KD'] [F.IsCocontinuous KD KD']
    {G : Sheaf KD GrpCat.{w}} {G' : Sheaf KD' GrpCat.{w}}
    (e : ∀ W : Dᵒᵖ, G.obj.obj W ≃* G'.obj.obj (op (F.obj W.unop)))
    (he : ∀ {W W' : Dᵒᵖ} (f : W ⟶ W') (g : G.obj.obj W),
      e W' (G.obj.map f g) = G'.obj.map (F.map f.unop).op (e W g))
    (P : Sheaf.Torsor G') (W : Dᵒᵖ) (g : G.obj.obj W)
    (p : (csaTransportTorsor F e he P).sheaf.obj.obj W) :
    (letI := (csaTransportTorsor F e he P).mulAction W
     g • p) =
      (letI := P.mulAction (op (F.obj W.unop))
     e W g • (show P.sheaf.obj.obj (op (F.obj W.unop)) from p)) :=
  rfl

/-- The transport of a morphism of torsors along a continuous and cocontinuous functor. -/
abbrev csaTransportHom (F : D ⥤ D') [F.IsContinuous KD KD'] [F.IsCocontinuous KD KD']
    {G : Sheaf KD GrpCat.{w}} {G' : Sheaf KD' GrpCat.{w}}
    (e : ∀ W : Dᵒᵖ, G.obj.obj W ≃* G'.obj.obj (op (F.obj W.unop)))
    (he : ∀ {W W' : Dᵒᵖ} (f : W ⟶ W') (g : G.obj.obj W),
      e W' (G.obj.map f g) = G'.obj.map (F.map f.unop).op (e W g))
    {P Q : Sheaf.Torsor G'} (φ : P ⟶ Q) :
    csaTransportTorsor F e he P ⟶ csaTransportTorsor F e he Q :=
  ⟨(F.sheafPushforwardContinuous (Type w) KD KD').map φ.hom, fun W g p =>
    φ.map_smul (op (F.obj W.unop)) (e W g) p⟩

/-- The transport of an isomorphism of torsors along a continuous and cocontinuous functor. -/
abbrev csaTransportIso (F : D ⥤ D') [F.IsContinuous KD KD'] [F.IsCocontinuous KD KD']
    {G : Sheaf KD GrpCat.{w}} {G' : Sheaf KD' GrpCat.{w}}
    (e : ∀ W : Dᵒᵖ, G.obj.obj W ≃* G'.obj.obj (op (F.obj W.unop)))
    (he : ∀ {W W' : Dᵒᵖ} (f : W ⟶ W') (g : G.obj.obj W),
      e W' (G.obj.map f g) = G'.obj.map (F.map f.unop).op (e W g))
    {P Q : Sheaf.Torsor G'} (φ : P ≅ Q) :
    csaTransportTorsor F e he P ≅ csaTransportTorsor F e he Q where
  hom := csaTransportHom F e he φ.hom
  inv := csaTransportHom F e he φ.inv
  hom_inv_id := Sheaf.Torsor.hom_ext (by
    change (F.sheafPushforwardContinuous (Type w) KD KD').map φ.hom.hom ≫
      (F.sheafPushforwardContinuous (Type w) KD KD').map φ.inv.hom = 𝟙 _
    rw [← Functor.map_comp]
    exact (congrArg (fun k => (F.sheafPushforwardContinuous (Type w) KD KD').map
      (Sheaf.Torsor.Hom.hom k)) φ.hom_inv_id).trans (CategoryTheory.Functor.map_id _ _))
  inv_hom_id := Sheaf.Torsor.hom_ext (by
    change (F.sheafPushforwardContinuous (Type w) KD KD').map φ.inv.hom ≫
      (F.sheafPushforwardContinuous (Type w) KD KD').map φ.hom.hom = 𝟙 _
    rw [← Functor.map_comp]
    exact (congrArg (fun k => (F.sheafPushforwardContinuous (Type w) KD KD').map
      (Sheaf.Torsor.Hom.hom k)) φ.inv_hom_id).trans (CategoryTheory.Functor.map_id _ _))

end GenericTorsorTransport

/-- The groups of `A₁` over `W` are those of `A₂` over `F W`, along `a : A₁ ≅ F^* A₂`. -/
def quotientTransportEquiv (F : X ⥤ Y)
    {A₁ : Sheaf J AddCommGrpCat.{w}} {A₂ : Sheaf K AddCommGrpCat.{w}}
    (a : A₁.obj ≅ F.op ⋙ A₂.obj) (W : Xᵒᵖ) :
    ((abelianSheafToGrpSheaf J).obj A₁).obj.obj W ≃*
      ((abelianSheafToGrpSheaf K).obj A₂).obj.obj (op (F.obj W.unop)) :=
  (abelianSheafToGrpSheafObjEquiv A₁ W).symm.trans
    ((AddEquiv.toMultiplicative (a.app W).addCommGroupIsoToAddEquiv).trans
      (abelianSheafToGrpSheafObjEquiv A₂ (op (F.obj W.unop))))

theorem quotientTransportEquiv_apply (F : X ⥤ Y)
    {A₁ : Sheaf J AddCommGrpCat.{w}} {A₂ : Sheaf K AddCommGrpCat.{w}}
    (a : A₁.obj ≅ F.op ⋙ A₂.obj) (W : Xᵒᵖ) (x : A₁.obj.obj W) :
    quotientTransportEquiv F a W (abelianSheafToGrpSheafObjEquiv A₁ W (Multiplicative.ofAdd x)) =
      abelianSheafToGrpSheafObjEquiv A₂ (op (F.obj W.unop))
        (Multiplicative.ofAdd (a.hom.app W x)) := by
  change abelianSheafToGrpSheafObjEquiv A₂ (op (F.obj W.unop))
    ((AddEquiv.toMultiplicative (a.app W).addCommGroupIsoToAddEquiv)
      ((abelianSheafToGrpSheafObjEquiv A₁ W).symm
        (abelianSheafToGrpSheafObjEquiv A₁ W (Multiplicative.ofAdd x)))) = _
  rw [MulEquiv.symm_apply_apply]
  rfl

theorem quotientTransportEquiv_natural (F : X ⥤ Y)
    {A₁ : Sheaf J AddCommGrpCat.{w}} {A₂ : Sheaf K AddCommGrpCat.{w}}
    (a : A₁.obj ≅ F.op ⋙ A₂.obj) {W W' : Xᵒᵖ} (f : W ⟶ W')
    (g : ((abelianSheafToGrpSheaf J).obj A₁).obj.obj W) :
    quotientTransportEquiv F a W' (((abelianSheafToGrpSheaf J).obj A₁).obj.map f g) =
      ((abelianSheafToGrpSheaf K).obj A₂).obj.map (F.map f.unop).op
        (quotientTransportEquiv F a W g) := by
  obtain ⟨x, rfl⟩ := (abelianSheafToGrpSheafObjEquiv A₁ W).surjective g
  obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective x
  simp only [abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv,
    quotientTransportEquiv_apply]
  exact congrArg (fun z => abelianSheafToGrpSheafObjEquiv A₂ _ (Multiplicative.ofAdd z))
    (ConcreteCategory.congr_hom (a.hom.naturality f) x)

variable (F : X ⥤ Y) [F.IsContinuous J K] [F.IsCocontinuous J K]
  {A₁ B₁ : Sheaf J AddCommGrpCat.{w}} {d₁ : A₁ ⟶ B₁}
  {A₂ B₂ : Sheaf K AddCommGrpCat.{w}} {d₂ : A₂ ⟶ B₂}
  (a : A₁.obj ≅ F.op ⋙ A₂.obj) (b : B₁.obj ≅ F.op ⋙ B₂.obj)
  (h : d₁.hom ≫ b.hom = a.hom ≫ Functor.whiskerLeft F.op d₂.hom)

/-- Transport of quotient objects `[B₂/A₂] ⥤ [B₁/A₁]` along a continuous and cocontinuous
functor `F` with `A₁ ≅ F^* A₂` and `B₁ ≅ F^* B₂` compatible with the arrows. This is an
abbreviation so that its object components are definitionally the transported torsors. -/
abbrev quotientTransport : QuotientObject K A₂ B₂ d₂ ⥤ QuotientObject J A₁ B₁ d₁ where
  obj x :=
    { torsor := csaTransportTorsor F (quotientTransportEquiv F a)
        (quotientTransportEquiv_natural F a) x.torsor
      toB := fun W p => b.inv.app (op W) (x.toB (F.obj W) p)
      toB_natural := fun {W W'} f p => by
        refine (ConcreteCategory.congr_hom (b.inv.naturality f.op) _).symm.trans ?_
        exact congrArg (b.inv.app (op W)) (x.toB_natural (F.map f) p)
      equivariant := fun W c p => by
        have hs : (csaTransportTorsor F (quotientTransportEquiv F a)
              (quotientTransportEquiv_natural F a) x.torsor).sheaf.obj.obj (op W) =
            x.torsor.sheaf.obj.obj (op (F.obj W)) := rfl
        have h₁ : x.toB (F.obj W)
              (@HSMul.hSMul _ (x.torsor.sheaf.obj.obj (op (F.obj W))) _ instHSMul
                (quotientTransportEquiv F a (op W)
                  (abelianSheafToGrpSheafObjEquiv A₁ (op W) (Multiplicative.ofAdd c))) p) =
            d₂.hom.app (op (F.obj W)) (a.hom.app (op W) c) + x.toB (F.obj W) p := by
          rw [quotientTransportEquiv_apply]
          exact x.equivariant _ _ _
        have h₂ : d₂.hom.app (op (F.obj W)) (a.hom.app (op W) c) =
            b.hom.app (op W) (d₁.hom.app (op W) c) :=
          (ConcreteCategory.congr_hom (NatTrans.congr_app h (op W)) c).symm
        have h₃ : b.inv.app (op W) (b.hom.app (op W) (d₁.hom.app (op W) c)) =
            d₁.hom.app (op W) c :=
          ConcreteCategory.congr_hom (b.hom_inv_id_app (op W)) _
        refine (congrArg (b.inv.app (op W)) (h₁.trans (by rw [h₂]))).trans ?_
        exact (map_add (b.inv.app (op W)).hom _ _).trans (congrArg (· + _) h₃) }
  map {x y} f :=
    { toIso := csaTransportIso F (quotientTransportEquiv F a)
        (quotientTransportEquiv_natural F a) f.toIso
      compatible := fun W p => congrArg (b.inv.app (op W)) (f.compatible (F.obj W) p) }
  map_id x := QuotientIso.ext (Iso.ext (Sheaf.Torsor.hom_ext
    ((F.sheafPushforwardContinuous (Type w) J K).map_id x.torsor.sheaf)))
  map_comp f g := QuotientIso.ext (Iso.ext (Sheaf.Torsor.hom_ext
    ((F.sheafPushforwardContinuous (Type w) J K).map_comp f.toIso.hom.hom g.toIso.hom.hom)))

/-- The underlying presheaf of the torsor of a transported quotient object is the precomposition
of the original torsor sheaf along `F`. -/
theorem quotientTransport_obj_torsor_sheaf (F : X ⥤ Y) [F.IsContinuous J K] [F.IsCocontinuous J K]
    {A₁ B₁ : Sheaf J AddCommGrpCat.{w}} {d₁ : A₁ ⟶ B₁}
    {A₂ B₂ : Sheaf K AddCommGrpCat.{w}} {d₂ : A₂ ⟶ B₂}
    (a : A₁.obj ≅ F.op ⋙ A₂.obj) (b : B₁.obj ≅ F.op ⋙ B₂.obj)
    (h : d₁.hom ≫ b.hom = a.hom ≫ Functor.whiskerLeft F.op d₂.hom)
    (x : QuotientObject K A₂ B₂ d₂) :
    (((quotientTransport F a b h).obj x).torsor.sheaf.obj) =
      F.op ⋙ x.torsor.sheaf.obj := by
  rfl

/-- The map to `B` of a transported quotient object is the inverse of `b` applied to the
original map to `B`. -/
theorem quotientTransport_obj_toB (F : X ⥤ Y) [F.IsContinuous J K] [F.IsCocontinuous J K]
    {A₁ B₁ : Sheaf J AddCommGrpCat.{w}} {d₁ : A₁ ⟶ B₁}
    {A₂ B₂ : Sheaf K AddCommGrpCat.{w}} {d₂ : A₂ ⟶ B₂}
    (a : A₁.obj ≅ F.op ⋙ A₂.obj) (b : B₁.obj ≅ F.op ⋙ B₂.obj)
    (h : d₁.hom ≫ b.hom = a.hom ≫ Functor.whiskerLeft F.op d₂.hom)
    (x : QuotientObject K A₂ B₂ d₂) (W : X)
    (p : ((quotientTransport F a b h).obj x).torsor.sheaf.obj.obj (op W)) :
    ((quotientTransport F a b h).obj x).toB W p =
      b.inv.app (op W) (x.toB (F.obj W) p) :=
  rfl

/-- If `G ⋙ F ≅ 𝟭` compatibly with the identifications of the sheaves, then transport along
`F` followed by transport along `G` is the identity. -/
noncomputable def quotientTransportCompIso (G : Y ⥤ X) [G.IsContinuous K J] [G.IsCocontinuous K J]
    (a₂ : A₂.obj ≅ G.op ⋙ A₁.obj) (b₂ : B₂.obj ≅ G.op ⋙ B₁.obj)
    (h₂ : d₂.hom ≫ b₂.hom = a₂.hom ≫ Functor.whiskerLeft G.op d₁.hom)
    (ε : G ⋙ F ≅ 𝟭 Y)
    (ha : ∀ Z : Y, a₂.hom.app (op Z) ≫ a.hom.app (op (G.obj Z)) =
      A₂.obj.map (ε.hom.app Z).op)
    (hb : ∀ Z : Y, b₂.hom.app (op Z) ≫ b.hom.app (op (G.obj Z)) =
      B₂.obj.map (ε.hom.app Z).op) :
    quotientTransport F a b h ⋙ quotientTransport G a₂ b₂ h₂ ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun x =>
      asIso (X := (quotientTransport F a b h ⋙ quotientTransport G a₂ b₂ h₂).obj x) (Y := x)
        { toIso := asIso
            (X := ((quotientTransport F a b h ⋙ quotientTransport G a₂ b₂ h₂).obj x).torsor)
            (Y := x.torsor)
            ⟨⟨{ app := fun Z => x.torsor.sheaf.obj.map (ε.inv.app Z.unop).op
                naturality := fun {Z Z'} f => by
                  change x.torsor.sheaf.obj.map (F.map (G.map f.unop)).op ≫
                      x.torsor.sheaf.obj.map (ε.inv.app Z'.unop).op =
                    x.torsor.sheaf.obj.map (ε.inv.app Z.unop).op ≫ x.torsor.sheaf.obj.map f
                  rw [← f.op_unop, ← x.torsor.sheaf.obj.map_comp,
                    ← x.torsor.sheaf.obj.map_comp, ← op_comp, ← op_comp]
                  exact congrArg (fun k => x.torsor.sheaf.obj.map k.op)
                    (ε.inv.naturality f.unop).symm }⟩, fun W g p => by
              obtain ⟨c, rfl⟩ := (abelianSheafToGrpSheafObjEquiv A₂ W).surjective g
              obtain ⟨c, rfl⟩ := Multiplicative.ofAdd.surjective c
              let p' : x.torsor.sheaf.obj.obj (op (F.obj (G.obj W.unop))) := p
              change x.torsor.sheaf.obj.map (ε.inv.app W.unop).op
                (@HSMul.hSMul _ (x.torsor.sheaf.obj.obj (op (F.obj (G.obj W.unop)))) _ instHSMul
                  (quotientTransportEquiv F a (op (G.obj W.unop))
                    (quotientTransportEquiv G a₂ W
                      (abelianSheafToGrpSheafObjEquiv A₂ W (Multiplicative.ofAdd c)))) p') = _
              rw [quotientTransportEquiv_apply, quotientTransportEquiv_apply]
              rw [x.torsor.map_smul]
              have hc : A₂.obj.map (ε.inv.app W.unop).op
                  (a.hom.app (op (G.obj W.unop)) (a₂.hom.app W c)) = c := by
                have h₁ : a.hom.app (op (G.obj W.unop)) (a₂.hom.app W c) =
                    A₂.obj.map (ε.hom.app W.unop).op c :=
                  ConcreteCategory.congr_hom (ha W.unop) c
                rw [h₁, ← ConcreteCategory.comp_apply, ← A₂.obj.map_comp, ← op_comp,
                  ε.inv_hom_id_app]
                exact ConcreteCategory.congr_hom (A₂.obj.map_id W) c
              have hmap := abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv
                (J := K) A₂ (ε.inv.app W.unop).op
                (Multiplicative.ofAdd
                  (a.hom.app (op (G.obj W.unop)) (a₂.hom.app W c)))
              erw [hmap]
              simp only [toAdd_ofAdd]
              rw [hc]
              simp only [Functor.id_obj]
              rfl⟩
          compatible := fun W p => by
            have h₁ : ∀ z : B₂.obj.obj (op (F.obj (G.obj W))),
                b₂.inv.app (op W) (b.inv.app (op (G.obj W)) z) =
                  B₂.obj.map (ε.inv.app W).op z := by
              intro z
              have h₃ : b.inv.app (op (G.obj W)) ≫ b₂.inv.app (op W) =
                  B₂.obj.map (ε.inv.app W).op := by
                rw [← cancel_epi (B₂.obj.map (ε.hom.app W).op), ← B₂.obj.map_comp, ← op_comp,
                  ε.inv_hom_id_app]
                rw [← hb W, Category.assoc, b.hom_inv_id_app_assoc, b₂.hom_inv_id_app]
                exact (B₂.obj.map_id _).symm
              exact ConcreteCategory.congr_hom h₃ z
            exact (x.toB_natural (ε.inv.app W) p).symm.trans (h₁ _).symm })
    (fun {x y} f => QuotientIso.ext (Iso.ext (Sheaf.Torsor.hom_ext (by
      ext Z p
      exact (f.toIso.hom.hom.hom.naturality_apply (ε.inv.app Z.unop).op p).symm))))

/-- Transport of quotient objects along an equivalence of sites is an equivalence. -/
theorem quotientTransport_isEquivalence (E : X ≌ Y)
    [E.functor.IsContinuous J K] [E.functor.IsCocontinuous J K]
    [E.inverse.IsContinuous K J] [E.inverse.IsCocontinuous K J]
    (a : A₁.obj ≅ E.functor.op ⋙ A₂.obj) (b : B₁.obj ≅ E.functor.op ⋙ B₂.obj)
    (h : d₁.hom ≫ b.hom = a.hom ≫ Functor.whiskerLeft E.functor.op d₂.hom) :
    (quotientTransport E.functor a b h).IsEquivalence := by
  let a₂ : A₂.obj ≅ E.inverse.op ⋙ A₁.obj :=
    Functor.isoWhiskerRight (NatIso.op E.counitIso) A₂.obj ≪≫
      Functor.isoWhiskerLeft E.inverse.op a.symm
  let b₂ : B₂.obj ≅ E.inverse.op ⋙ B₁.obj :=
    Functor.isoWhiskerRight (NatIso.op E.counitIso) B₂.obj ≪≫
      Functor.isoWhiskerLeft E.inverse.op b.symm
  have ha₂ : ∀ Z : Y, a₂.hom.app (op Z) =
      A₂.obj.map (E.counit.app Z).op ≫ a.inv.app (op (E.inverse.obj Z)) := fun Z => rfl
  have hb₂ : ∀ Z : Y, b₂.hom.app (op Z) =
      B₂.obj.map (E.counit.app Z).op ≫ b.inv.app (op (E.inverse.obj Z)) := fun Z => rfl
  have h₂ : d₂.hom ≫ b₂.hom = a₂.hom ≫ Functor.whiskerLeft E.inverse.op d₁.hom := by
    apply NatTrans.ext
    funext Z
    obtain ⟨Z⟩ := Z
    rw [NatTrans.comp_app, NatTrans.comp_app, ha₂, hb₂]
    have hinv : a.inv.app (op (E.inverse.obj Z)) ≫ d₁.hom.app (op (E.inverse.obj Z)) =
        d₂.hom.app (op (E.functor.obj (E.inverse.obj Z))) ≫ b.inv.app (op (E.inverse.obj Z)) := by
      have h₃ := NatTrans.congr_app h (op (E.inverse.obj Z))
      rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerLeft_app] at h₃
      rw [← cancel_epi (a.hom.app (op (E.inverse.obj Z))), ← cancel_mono
        (b.hom.app (op (E.inverse.obj Z)))]
      simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Iso.inv_hom_id_app,
        Category.comp_id]
      exact h₃
    rw [Category.assoc, Functor.whiskerLeft_app]
    change d₂.hom.app (op Z) ≫ B₂.obj.map (E.counit.app Z).op ≫
      b.inv.app (op (E.inverse.obj Z)) =
        A₂.obj.map (E.counit.app Z).op ≫ a.inv.app (op (E.inverse.obj Z)) ≫
          d₁.hom.app (op (E.inverse.obj Z))
    rw [hinv]
    rw [← Category.assoc (A₂.obj.map (E.counit.app Z).op),
      ← Category.assoc (d₂.hom.app (op Z))]
    exact congrArg (fun k => k ≫ b.inv.app (op (E.inverse.obj Z)))
      (by simp)
  refine Functor.IsEquivalence.mk' (quotientTransport E.inverse a₂ b₂ h₂) ?_ ?_
  · refine (quotientTransportCompIso E.functor a b h E.inverse a₂ b₂ h₂ E.counitIso
      (fun Z => by
        rw [ha₂, Category.assoc, a.inv_hom_id_app]
        exact Category.comp_id _)
      (fun Z => by
        rw [hb₂, Category.assoc, b.inv_hom_id_app]
        exact Category.comp_id _)).symm
  · refine quotientTransportCompIso E.inverse a₂ b₂ h₂ E.functor a b h E.unitIso.symm
      (fun Z => ?_) (fun Z => ?_)
    · rw [ha₂]
      rw [E.counit_app_functor]
      have h₃ := a.hom.naturality (E.unitInv.app Z).op
      change a.hom.app (op Z) ≫ A₂.obj.map (E.functor.map (E.unitInv.app Z)).op ≫
          a.inv.app (op (E.inverse.obj (E.functor.obj Z))) = A₁.obj.map (E.unitInv.app Z).op
      rw [← Category.assoc]
      erw [← h₃]
      rw [Category.assoc]
      change A₁.obj.map (E.unitInv.app Z).op ≫
        (a.hom.app (op (E.inverse.obj (E.functor.obj Z))) ≫
          a.inv.app (op (E.inverse.obj (E.functor.obj Z)))) =
        A₁.obj.map (E.unitInv.app Z).op
      rw [a.hom_inv_id_app]
      exact Category.comp_id _
    · rw [hb₂]
      rw [E.counit_app_functor]
      have h₃ := b.hom.naturality (E.unitInv.app Z).op
      change b.hom.app (op Z) ≫ B₂.obj.map (E.functor.map (E.unitInv.app Z)).op ≫
          b.inv.app (op (E.inverse.obj (E.functor.obj Z))) = B₁.obj.map (E.unitInv.app Z).op
      rw [← Category.assoc]
      erw [← h₃]
      rw [Category.assoc]
      change B₁.obj.map (E.unitInv.app Z).op ≫
        (b.hom.app (op (E.inverse.obj (E.functor.obj Z))) ≫
          b.inv.app (op (E.inverse.obj (E.functor.obj Z)))) =
        B₁.obj.map (E.unitInv.app Z).op
      rw [b.hom_inv_id_app]
      exact Category.comp_id _

end HodgeAtoms.Stack
