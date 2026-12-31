module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.two_term_complex_functoriality.pushforward_translation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.abelian_quotient_stack

@[expose] public section

universe v u
open CategoryTheory Opposite
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {A B A' B' : Sheaf J AddCommGrpCat.{max u v}}

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.two_term_complex_functoriality.pushforward_properties"]
theorem CategoryTheory.Sheaf.Torsor.balancedTorsor_properties (P : CategoryTheory.Sheaf.Torsor ((CategoryTheory.abelianSheafToGrpSheaf J).obj A)) (φ : A ⟶ A') :
    Presheaf.IsSheaf J (P.balancedPresheaf φ) ∧
    (∀ {X Y : C} (f : X ⟶ Y) (a : A'.obj.obj (op Y))
      (p : (P.balancedPresheaf φ).obj (op Y)),
      (P.balancedPresheaf φ).map f.op (P.balancedTranslation φ Y a p) =
        P.balancedTranslation φ X (A'.obj.map f.op a) ((P.balancedPresheaf φ).map f.op p)) ∧
    (∀ X (p : (P.balancedPresheaf φ).obj (op X)), P.balancedTranslation φ X 0 p = p) ∧
    (∀ X (a b : A'.obj.obj (op X)) (p : (P.balancedPresheaf φ).obj (op X)),
      P.balancedTranslation φ X (a + b) p =
        P.balancedTranslation φ X a (P.balancedTranslation φ X b p)) ∧
    (∀ X (a : A'.obj.obj (op X)) (p : (P.balancedPresheaf φ).obj (op X)),
      P.balancedTranslation φ X a p = p → a = 0) ∧
    (∀ X (p q : (P.balancedPresheaf φ).obj (op X)),
      ∃ S : Sieve X, S ∈ J X ∧ ∀ ⦃Y : C⦄ (f : Y ⟶ X), S f →
        ∃ a : A'.obj.obj (op Y),
          P.balancedTranslation φ Y a ((P.balancedPresheaf φ).map f.op p) =
            (P.balancedPresheaf φ).map f.op q) ∧
    (∀ X : C, ∃ S : Sieve X, S ∈ J X ∧ ∀ ⦃Y : C⦄ (f : Y ⟶ X), S f →
      Nonempty ((P.balancedPresheaf φ).obj (op Y))) := by
  classical
  let F := A'.obj ⋙ forget AddCommGrpCat
  have hF : Presieve.IsSheaf J F := (isSheaf_iff_isSheaf_of_type _ _).mp ((Presheaf.isSheaf_iff_isSheaf_forget J A'.obj (forget AddCommGrpCat)).mp A'.property)
  have hH : Presieve.IsSheaf J (presheafHom P.sheaf.obj F) := (isSheaf_iff_isSheaf_of_type _ _).mp (Presheaf.IsSheaf.hom _ _ ((isSheaf_iff_isSheaf_of_type _ _).mpr hF))
  have sheaf : Presieve.IsSheaf J (P.balancedPresheaf φ) := by
    intro X S hS t ht; let u : Presieve.FamilyOfElements (presheafHom P.sheaf.obj F) S.arrows := fun Y f hf => (t f hf).1; have hu : u.Compatible := by
      intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ w; exact congrArg Subtype.val (ht g₁ g₂ h₁ h₂ w)
    obtain ⟨s, hs, uniq⟩ := hH S hS u hu
    have hsapp : ∀ (Y : C) (g : Y ⟶ X) (hg : S g), s.app (op (Over.mk g)) = (t g hg).1.app (op (Over.mk (𝟙 Y))) := by
      intro Y g hg; have h := congrArg (fun z => z.app (op (Over.mk (𝟙 Y)))) (hs g hg); exact (presheafHom_map_app_op_mk_id g s).symm.trans h
    have law : ∀ (W : Over X) (a : A.obj.obj (op W.left)) (p : P.sheaf.obj.obj (op W.left)), s.app (op W) (P.act W.left a p) = @Sub.sub (A'.obj.obj (op W.left)) _ (s.app (op W) p) (φ.hom.app _ a) := by
      intro W a p; apply (hF (S.pullback W.hom) (J.pullback_stable W.hom hS)).isSeparatedFor.ext
      intro Y f hf; have hn : ∀ q, A'.obj.map f.op (s.app (op W) q) = s.app (op (Over.mk (f ≫ W.hom))) (P.sheaf.obj.map f.op q) := by
        intro q; exact (ConcreteCategory.congr_hom (s.naturality (Over.homMk f : Over.mk (f ≫ W.hom) ⟶ W).op) q).symm
      have hφ := ConcreteCategory.congr_hom (φ.hom.naturality f.op) a
      change φ.hom.app _ (A.obj.map f.op a) = A'.obj.map f.op (φ.hom.app _ a) at hφ; change A'.obj.map f.op (s.app (op W) (P.act W.left a p)) = A'.obj.map f.op (@Sub.sub (A'.obj.obj (op W.left)) _ (s.app (op W) p) (φ.hom.app _ a)); have hm : A'.obj.map f.op (@Sub.sub (A'.obj.obj (op W.left)) _ (s.app (op W) p) (φ.hom.app _ a)) = @Sub.sub (A'.obj.obj (op Y)) _ (A'.obj.map f.op (s.app (op W) p)) (A'.obj.map f.op (φ.hom.app _ a)) := (A'.obj.map f.op).hom.map_sub _ _; rw [hm, hn, P.act_natural, hn, ← hφ, hsapp Y (f ≫ W.hom) hf]; exact (t (f ≫ W.hom) hf).2 (Over.mk (𝟙 Y)) (A.obj.map f.op a) (P.sheaf.obj.map f.op p)
    refine ⟨⟨s, law⟩, ?_, ?_⟩
    · intro Y f hf; apply Subtype.ext; exact hs f hf
    · intro z hz; apply Subtype.ext
      exact uniq z.1 (fun Y f hf => congrArg Subtype.val (hz f hf))
  have inj : ∀ (Y : C) (r : P.sheaf.obj.obj (op Y)) (s t : (P.balancedPresheaf φ).obj (op Y)), s.1.app (op (Over.mk (𝟙 Y))) r = t.1.app (op (Over.mk (𝟙 Y))) r → s = t := by
    intro Y r s t he
    apply Subtype.ext; apply NatTrans.ext; funext W; ext q
    obtain ⟨a, ha, _⟩ := P.exists_unique_diff W.unop.left (P.sheaf.obj.map W.unop.hom.op r) q
    have hs := ConcreteCategory.congr_hom (s.1.naturality (Over.homMk W.unop.hom : W.unop ⟶ Over.mk (𝟙 Y)).op) r
    have ht := ConcreteCategory.congr_hom (t.1.naturality (Over.homMk W.unop.hom : W.unop ⟶ Over.mk (𝟙 Y)).op) r
    change s.1.app W (P.sheaf.obj.map W.unop.hom.op r) = A'.obj.map W.unop.hom.op (s.1.app (op (Over.mk (𝟙 Y))) r) at hs
    change t.1.app W (P.sheaf.obj.map W.unop.hom.op r) = A'.obj.map W.unop.hom.op (t.1.app (op (Over.mk (𝟙 Y))) r) at ht
    change s.1.app W q = t.1.app W q
    rw [← ha, s.2 W.unop a, t.2 W.unop a]
    exact congrArg (fun z : A'.obj.obj (op W.unop.left) => z - φ.hom.app _ a) (hs.trans ((congrArg (fun z => A'.obj.map W.unop.hom.op z) he).trans ht.symm))
  have local_section : ∀ (Y : C), P.sheaf.obj.obj (op Y) → Nonempty ((P.balancedPresheaf φ).obj (op Y)) := by
    intro Y r
    let δ : ∀ (W : Over Y), P.sheaf.obj.obj (op W.left) → A.obj.obj (op W.left) := fun W q => Classical.choose (P.exists_unique_diff W.left (P.sheaf.obj.map W.hom.op r) q)
    have hd : ∀ W q, P.act W.left (δ W q) (P.sheaf.obj.map W.hom.op r) = q := fun W q => (Classical.choose_spec (P.exists_unique_diff W.left (P.sheaf.obj.map W.hom.op r) q)).1
    have hu : ∀ W q a, P.act W.left a (P.sheaf.obj.map W.hom.op r) = q → a = δ W q := fun W q a h => (Classical.choose_spec (P.exists_unique_diff W.left (P.sheaf.obj.map W.hom.op r) q)).2 a h
    have hn : ∀ {W W' : (Over Y)ᵒᵖ} (f : W ⟶ W') q, A.obj.map f.unop.left.op (δ W.unop q) = δ W'.unop (P.sheaf.obj.map f.unop.left.op q) := by
      intro W W' f q; apply hu
      have hr : P.sheaf.obj.map f.unop.left.op (P.sheaf.obj.map W.unop.hom.op r) = P.sheaf.obj.map W'.unop.hom.op r := by
        change (P.sheaf.obj.map W.unop.hom.op ≫ P.sheaf.obj.map f.unop.left.op) r = _
        rw [← P.sheaf.obj.map_comp, ← op_comp, Over.w f.unop]
      rw [← hr, ← P.act_natural, hd]
    have ht : ∀ W a q, δ W (P.act W.left a q) = a + δ W q := by
      intro W a q; symm; apply hu; rw [P.act_add, hd]
    refine ⟨⟨{ app := fun W => TypeCat.ofHom (fun q => -(φ.hom.app _ (δ W.unop q))), naturality := ?_ }, ?_⟩⟩
    · intro W W' f; ext q
      have hφ := ConcreteCategory.congr_hom (φ.hom.naturality f.unop.left.op) (δ W.unop q)
      change φ.hom.app _ (A.obj.map f.unop.left.op (δ W.unop q)) = A'.obj.map f.unop.left.op (φ.hom.app _ (δ W.unop q)) at hφ
      change -(φ.hom.app _ (δ W'.unop (P.sheaf.obj.map f.unop.left.op q))) = A'.obj.map f.unop.left.op (-(φ.hom.app _ (δ W.unop q)))
      rw [(A'.obj.map _).hom.map_neg, ← hφ, hn]
    · intro W a q
      change -(φ.hom.app _ (δ W (P.act W.left a q))) = -(φ.hom.app _ (δ W q)) - φ.hom.app _ a
      rw [ht, (φ.hom.app _).hom.map_add]; abel
  refine ⟨(isSheaf_iff_isSheaf_of_type _ _).mpr sheaf, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X Y f a p
    apply Subtype.ext; apply NatTrans.ext; funext W; ext q
    change @Add.add (A'.obj.obj (op W.unop.left)) _ _ (A'.obj.map (W.unop.hom ≫ f).op a) = @Add.add (A'.obj.obj (op W.unop.left)) _ _ (A'.obj.map W.unop.hom.op (A'.obj.map f.op a))
    congr 1; exact ConcreteCategory.congr_hom (A'.obj.map_comp f.op W.unop.hom.op) a
  · intro X p; apply Subtype.ext; apply NatTrans.ext; funext W; ext q
    let z : A'.obj.obj (op W.unop.left) := p.1.app W q
    change z + A'.obj.map W.unop.hom.op 0 = z
    exact (congrArg (fun a => z + a) ((A'.obj.map _).hom.map_zero)).trans (add_zero z)
  · intro X a b p; apply Subtype.ext; apply NatTrans.ext; funext W; ext q
    let z : A'.obj.obj (op W.unop.left) := p.1.app W q
    change z + A'.obj.map W.unop.hom.op (a + b) = (z + A'.obj.map W.unop.hom.op b) + A'.obj.map W.unop.hom.op a
    rw [(A'.obj.map _).hom.map_add]; abel
  · intro X a p he
    obtain ⟨S, hS, hl⟩ := P.locally_nonempty X
    apply (hF S hS).isSeparatedFor.ext
    intro Y f hf
    let r := Classical.choice (hl f hf)
    have h := congrArg (fun z => z.1.app (op (Over.mk f)) r) he
    change @Add.add (A'.obj.obj (op Y)) _ (p.1.app (op (Over.mk f)) r) (A'.obj.map f.op a) = p.1.app (op (Over.mk f)) r at h
    change A'.obj.map f.op a = A'.obj.map f.op 0
    exact (add_left_cancel (h.trans (add_zero _).symm)).trans ((A'.obj.map _).hom.map_zero).symm
  · intro X p q; obtain ⟨S, hS, hl⟩ := P.locally_nonempty X; refine ⟨S, hS, ?_⟩
    intro Y f hf; let r := Classical.choice (hl f hf)
    let s := (P.balancedPresheaf φ).map f.op p; let t := (P.balancedPresheaf φ).map f.op q
    refine ⟨@Sub.sub (A'.obj.obj (op Y)) _ (t.1.app (op (Over.mk (𝟙 Y))) r) (s.1.app (op (Over.mk (𝟙 Y))) r), ?_⟩
    apply inj Y r
    let z : A'.obj.obj (op Y) := s.1.app (op (Over.mk (𝟙 Y))) r
    let w : A'.obj.obj (op Y) := t.1.app (op (Over.mk (𝟙 Y))) r
    change z + A'.obj.map (𝟙 Y).op (w - z) = w
    rw [op_id, A'.obj.map_id]; change z + (w - z) = w; abel
  · intro X; obtain ⟨S, hS, hl⟩ := P.locally_nonempty X; exact ⟨S, hS, fun Y f hf => local_section Y (Classical.choice (hl f hf))⟩

end
